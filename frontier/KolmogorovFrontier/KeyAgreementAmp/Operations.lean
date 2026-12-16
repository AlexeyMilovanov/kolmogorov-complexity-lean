/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Crypto.Computational.KeyExchange.KeyGuessing
public import KolmogorovFrontier.Shared.Protocols
public import KolmogorovFrontier.KeyAgreementHardness.Activation
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.PolyTime

/-!
# Operations on alternating protocols and a Goldreich–Levin step with a unique decoder

Algebra of strictly alternating protocols: the transcript is characterized by its bit equations;
two protocols can be run one after the other (`AltProtocol.seq`, the second one reading the
outputs of the first as private inputs), and a protocol can be repeated `N κ` times with
independent coins (`AltProtocol.power`). Both operations preserve polynomial time, and their
executions are the expected compositions of laws.

The Goldreich–Levin step appends one round in which Alice sends a uniform `R`; the new keys are
the single bits `⟨R, key⟩`. A key guesser for the new protocol is turned into a key guesser for the
old one by unique decoding: for each coordinate `i`, a majority of `2m` votes
`pred R xor pred (R ⊕ eᵢ)` recovers `keyᵢ` when the predictor agrees with `⟨R, key⟩` with
probability at least `7/8`. Hence a guessing bound `1 - κ^{-β}` for the old protocol gives the
guessing bound `1 - κ^{-β}/10` for the new one.

## Main definitions

* `Cslib.Crypto.AltProtocol.seq`, `Cslib.Crypto.AltProtocol.power`: sequential composition and
  independent repetition.
* `Cslib.Crypto.AltProtocol.glSend`, `Cslib.Crypto.AltProtocol.glBit`: the inner-product bit.
* `Cslib.Crypto.glVote`, `Cslib.Crypto.glMajority`, `Cslib.Crypto.glDecode`: the unique decoder.
* `Cslib.Crypto.AltProtocol.glGuesser`: the reduction of key guessers.

## Main results

* `Cslib.Crypto.AltProtocol.transcript_eq_of_spec`: characterization of the transcript.
* `Cslib.Crypto.AltProtocol.isPoly_seq`, `Cslib.Crypto.AltProtocol.isPoly_power`,
  `Cslib.Crypto.AltProtocol.execute_seq`, `Cslib.Crypto.AltProtocol.execute_power`.
* `Cslib.Crypto.glDecode_correct`: agreement `7/8` is decoded with error `L · (3/4)^m`.
* `Cslib.Crypto.AltProtocol.guessBound_glBit`: the guessing bound of the one-bit protocol.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Appendix B.2.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Crypto.AltProtocol

/-- Every bit of the transcript is the message of the party whose turn it is (Alice at even
positions), computed on the transcript prefix before it. -/
theorem getElem_transcript (Q : AltProtocol) (κ : ℕ) (xA xB rA rB : List Bool) (p : ℕ)
    (hp : p < (Q.transcript κ xA xB rA rB).length) :
    (Q.transcript κ xA xB rA rB)[p] =
      if p % 2 = 0 then Q.msgA κ xA rA ((Q.transcript κ xA xB rA rB).take p)
      else Q.msgB κ xB rB ((Q.transcript κ xA xB rA rB).take p) := by
  let step : List Bool → ℕ → List Bool := fun t i =>
    t ++ [if i % 2 = 0 then Q.msgA κ xA rA t else Q.msgB κ xB rB t]
  let F : ℕ → List Bool := fun n => (List.range n).foldl step []
  have hsucc (n : ℕ) : F (n + 1) = F n ++
      [if n % 2 = 0 then Q.msgA κ xA rA (F n) else Q.msgB κ xB rB (F n)] := by
    dsimp [F, step]
    rw [List.range_succ, List.foldl_append]
    simp
  have hlen (n : ℕ) : (F n).length = n := by
    induction n with
    | zero => simp [F, step]
    | succ n ih => rw [hsucc]; simp [ih]
  have hprefix : ∀ {n m : ℕ}, n ≤ m → F n <+: F m := by
    intro n m hnm
    induction m generalizing n with
    | zero =>
        have hn : n = 0 := by omega
        subst n
        exact List.prefix_refl _
    | succ m ih =>
        rw [hsucc]
        by_cases hle : n ≤ m
        · exact (ih hle).trans (List.prefix_append _ _)
        · have hn : n = m + 1 := by omega
          subst n
          rw [hsucc]
  change p < (F (Q.rounds κ)).length at hp
  have hpRounds : p < Q.rounds κ := by
    rw [hlen] at hp
    exact hp
  change (F (Q.rounds κ))[p] =
    if p % 2 = 0 then Q.msgA κ xA rA ((F (Q.rounds κ)).take p)
    else Q.msgB κ xB rB ((F (Q.rounds κ)).take p)
  have hpnext : p + 1 ≤ Q.rounds κ := by omega
  have hpre : F (p + 1) <+: F (Q.rounds κ) := hprefix hpnext
  have hpidx : p < (F (p + 1)).length := by rw [hlen]; omega
  have hTidx : p < (F (Q.rounds κ)).length := by rw [hlen]; exact hpRounds
  have hget : (F (p + 1))[p]'hpidx = (F (Q.rounds κ))[p]'hTidx :=
    List.IsPrefix.getElem hpre hpidx
  have hbit : (F (p + 1))[p]'hpidx =
      if p % 2 = 0 then Q.msgA κ xA rA (F p) else Q.msgB κ xB rB (F p) := by
    simp only [hsucc]
    rw [List.getElem_append_right (by rw [hlen])]
    simp [hlen]
  have htake : F p = (F (Q.rounds κ)).take p := by
    have h := List.prefix_iff_eq_take.mp (hprefix (Nat.le_of_lt hpRounds))
    rw [hlen] at h
    exact h
  calc
    (F (Q.rounds κ))[p]'hTidx = (F (p + 1))[p]'hpidx := hget.symm
    _ = if p % 2 = 0 then Q.msgA κ xA rA (F p) else Q.msgB κ xB rB (F p) := hbit
    _ = if p % 2 = 0 then Q.msgA κ xA rA ((F (Q.rounds κ)).take p)
        else Q.msgB κ xB rB ((F (Q.rounds κ)).take p) := by rw [htake]

/-- A list of length `Q.rounds κ` whose bits satisfy the message equations of the protocol is
the transcript. -/
theorem transcript_eq_of_spec {Q : AltProtocol} {κ : ℕ} {xA xB rA rB t : List Bool}
    (hlen : t.length = Q.rounds κ)
    (hbit : ∀ (p : ℕ) (hp : p < t.length), t[p] =
      if p % 2 = 0 then Q.msgA κ xA rA (t.take p) else Q.msgB κ xB rB (t.take p)) :
    Q.transcript κ xA xB rA rB = t := by
  let F : ℕ → List Bool := fun n =>
    (List.range n).foldl
      (fun u i => u ++ [if i % 2 = 0 then Q.msgA κ xA rA u else Q.msgB κ xB rB u]) []
  have hsucc (n : ℕ) : F (n + 1) = F n ++
      [if n % 2 = 0 then Q.msgA κ xA rA (F n) else Q.msgB κ xB rB (F n)] := by
    dsimp [F]
    rw [List.range_succ, List.foldl_append]
    simp
  have hprefix : ∀ n, n ≤ Q.rounds κ → F n = t.take n := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [F]
    | succ n ih =>
        intro hn
        have hnlt : n < t.length := by rw [hlen]; omega
        rw [hsucc]
        rw [ih (by omega)]
        rw [← hbit n hnlt]
        rw [List.take_add_one, List.getElem?_eq_getElem hnlt]
        simp
  change F (Q.rounds κ) = t
  simpa [← hlen] using hprefix (Q.rounds κ) (Nat.le_refl _)

/-- The number of rounds of `Q` padded to an even number. -/
def evenRounds (Q : AltProtocol) (κ : ℕ) : ℕ := Q.rounds κ + Q.rounds κ % 2

/-- Sequential composition: run `Q` on the first coins of each party, pad with one dummy bit
if `Q` has an odd number of rounds, then run `R` on the remaining coins with each party's
output of `Q` as its private input. The outputs are those of `R`. -/
def seq (Q R : AltProtocol) : AltProtocol where
  rounds κ := Q.evenRounds κ + R.rounds κ
  coinsA κ := Q.coinsA κ + R.coinsA κ
  coinsB κ := Q.coinsB κ + R.coinsB κ
  msgA κ x r t :=
    if t.length < Q.rounds κ then Q.msgA κ x (r.take (Q.coinsA κ)) t
    else if t.length < Q.evenRounds κ then false
    else R.msgA κ (Q.outA κ x (r.take (Q.coinsA κ)) (t.take (Q.rounds κ)))
      (r.drop (Q.coinsA κ)) (t.drop (Q.evenRounds κ))
  msgB κ x r t :=
    if t.length < Q.rounds κ then Q.msgB κ x (r.take (Q.coinsB κ)) t
    else if t.length < Q.evenRounds κ then false
    else R.msgB κ (Q.outB κ x (r.take (Q.coinsB κ)) (t.take (Q.rounds κ)))
      (r.drop (Q.coinsB κ)) (t.drop (Q.evenRounds κ))
  outA κ x r t := R.outA κ (Q.outA κ x (r.take (Q.coinsA κ)) (t.take (Q.rounds κ)))
    (r.drop (Q.coinsA κ)) (t.drop (Q.evenRounds κ))
  outB κ x r t := R.outB κ (Q.outB κ x (r.take (Q.coinsB κ)) (t.take (Q.rounds κ)))
    (r.drop (Q.coinsB κ)) (t.drop (Q.evenRounds κ))

/-- The run of a sequential composition: the transcript of `Q`, the padding bit, the transcript
of `R` run on the outputs of `Q`, and the outputs of `R`. -/
theorem run_seq (Q R : AltProtocol) (κ : ℕ) (xA xB rA rB : List Bool) :
    (Q.seq R).run κ xA xB rA rB =
      let oQ := Q.run κ xA xB (rA.take (Q.coinsA κ)) (rB.take (Q.coinsB κ))
      let oR := R.run κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ)) (rB.drop (Q.coinsB κ))
      (oQ.1 ++ List.replicate (Q.rounds κ % 2) false ++ oR.1, oR.2.1, oR.2.2) := by
  let oQ := Q.run κ xA xB (rA.take (Q.coinsA κ)) (rB.take (Q.coinsB κ))
  let oR := R.run κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ)) (rB.drop (Q.coinsB κ))
  let pad := List.replicate (Q.rounds κ % 2) false
  let t := oQ.1 ++ pad ++ oR.1
  have hQlen : oQ.1.length = Q.rounds κ := by
    dsimp [oQ, run]
    exact length_transcript Q κ xA xB (rA.take (Q.coinsA κ)) (rB.take (Q.coinsB κ))
  have hRlen : oR.1.length = R.rounds κ := by
    dsimp [oR, oQ, run]
    exact length_transcript R κ oQ.2.1 oQ.2.2
      (rA.drop (Q.coinsA κ)) (rB.drop (Q.coinsB κ))
  have hpadlen : pad.length = Q.rounds κ % 2 := by simp [pad]
  have hfirst : (oQ.1 ++ pad).length = Q.evenRounds κ := by
    simp [List.length_append, evenRounds, hQlen, hpadlen]
  have htlen : t.length = (Q.seq R).rounds κ := by
    simp [t, pad, seq, evenRounds, hQlen, hRlen]
    omega
  have hroundle : Q.rounds κ ≤ Q.evenRounds κ := by simp [evenRounds]
  have hoQA : Q.outA κ xA (rA.take (Q.coinsA κ)) oQ.1 = oQ.2.1 := rfl
  have hoQB : Q.outB κ xB (rB.take (Q.coinsB κ)) oQ.1 = oQ.2.2 := rfl
  have hbit : ∀ (p : ℕ) (hp : p < t.length), t[p] =
      if p % 2 = 0 then (Q.seq R).msgA κ xA rA (t.take p)
      else (Q.seq R).msgB κ xB rB (t.take p) := by
    intro p hp
    have htakeLen : (t.take p).length = p := by
      simp [List.length_take]
      omega
    by_cases hpQ : p < Q.rounds κ
    · have hidxQ : p < oQ.1.length := by omega
      have htakeQ : t.take p = oQ.1.take p := by
        dsimp [t]
        rw [List.append_assoc]
        exact List.take_append_of_le_length (Nat.le_of_lt hidxQ)
      have hgetQ : t[p] = oQ.1[p] := by
        change ((oQ.1 ++ pad) ++ oR.1)[p] = oQ.1[p]
        have hidxFirst : p < (oQ.1 ++ pad).length := by
          rw [hfirst]
          omega
        calc
          ((oQ.1 ++ pad) ++ oR.1)[p] = (oQ.1 ++ pad)[p] :=
            List.getElem_append_left hidxFirst
          _ = oQ.1[p] := List.getElem_append_left hidxQ
      have hQidx : p < (Q.transcript κ xA xB
          (rA.take (Q.coinsA κ)) (rB.take (Q.coinsB κ))).length := by
        rw [length_transcript]
        exact hpQ
      have hQbit : oQ.1[p] =
          if p % 2 = 0 then Q.msgA κ xA (rA.take (Q.coinsA κ))
            ((Q.transcript κ xA xB (rA.take (Q.coinsA κ))
              (rB.take (Q.coinsB κ))).take p)
          else Q.msgB κ xB (rB.take (Q.coinsB κ))
            ((Q.transcript κ xA xB (rA.take (Q.coinsA κ))
              (rB.take (Q.coinsB κ))).take p) := by
        change (Q.transcript κ xA xB (rA.take (Q.coinsA κ))
          (rB.take (Q.coinsB κ)))[p] = _
        exact getElem_transcript Q κ xA xB
          (rA.take (Q.coinsA κ)) (rB.take (Q.coinsB κ)) p hQidx
      have hoQtake : oQ.1.take p =
          (Q.transcript κ xA xB (rA.take (Q.coinsA κ))
            (rB.take (Q.coinsB κ))).take p := rfl
      calc
        t[p] = oQ.1[p] := hgetQ
        _ = if p % 2 = 0 then Q.msgA κ xA (rA.take (Q.coinsA κ))
              ((Q.transcript κ xA xB (rA.take (Q.coinsA κ))
                (rB.take (Q.coinsB κ))).take p)
            else Q.msgB κ xB (rB.take (Q.coinsB κ))
              ((Q.transcript κ xA xB (rA.take (Q.coinsA κ))
                (rB.take (Q.coinsB κ))).take p) := hQbit
        _ = if p % 2 = 0 then (Q.seq R).msgA κ xA rA (t.take p)
            else (Q.seq R).msgB κ xB rB (t.take p) := by
          rw [htakeQ, hoQtake]
          by_cases heven : p % 2 = 0 <;> simp [seq, hpQ, heven]
    · have hqle : Q.rounds κ ≤ p := Nat.le_of_not_gt hpQ
      by_cases hpH : p < Q.evenRounds κ
      · have hmodlt : Q.rounds κ % 2 < 2 := Nat.mod_lt _ (by omega)
        have hpH' : p < Q.rounds κ + Q.rounds κ % 2 := by
          simpa [evenRounds] using hpH
        have hpad : Q.rounds κ % 2 = 1 ∧ p = Q.rounds κ := by
          constructor <;> omega
        have hgetPad : t[p] = false := by
          simp [t, pad, hQlen, hpad.1, hpad.2]
        have hodd : p % 2 = 1 := by rw [hpad.2]; omega
        calc
          t[p] = false := hgetPad
          _ = if p % 2 = 0 then (Q.seq R).msgA κ xA rA (t.take p)
              else (Q.seq R).msgB κ xB rB (t.take p) := by
            rw [hodd]
            change false = (if (t.take p).length < Q.rounds κ then
              Q.msgB κ xB (rB.take (Q.coinsB κ)) (t.take p)
              else if (t.take p).length < Q.evenRounds κ then false
              else R.msgB κ
                (Q.outB κ xB (rB.take (Q.coinsB κ)) ((t.take p).take (Q.rounds κ)))
                (rB.drop (Q.coinsB κ)) ((t.take p).drop (Q.evenRounds κ)))
            have hnot : ¬ (t.take p).length < Q.rounds κ := by
              rw [htakeLen, hpad.2]
              omega
            have hyes : (t.take p).length < Q.evenRounds κ := by
              rw [htakeLen, hpad.2]
              simp [evenRounds, hpad.1]
            simp only [ite_eq_right hnot, ite_eq_left hyes]
      · have htail : Q.evenRounds κ ≤ p := Nat.le_of_not_gt hpH
        let pR := p - (oQ.1 ++ pad).length
        have hpRall : p < Q.evenRounds κ + R.rounds κ := by
          calc
            p < t.length := hp
            _ = Q.evenRounds κ + R.rounds κ := by simpa [seq] using htlen
        have hidxR : pR < oR.1.length := by
          rw [hRlen]
          dsimp [pR]
          rw [hfirst]
          omega
        have htakeTail : t.take p = (oQ.1 ++ pad) ++ oR.1.take pR := by
          dsimp [t]
          rw [List.take_append]
          rw [List.take_of_length_le (by rw [hfirst]; exact htail)]
        have hgetTail : t[p] = oR.1[pR] := by
          change ((oQ.1 ++ pad) ++ oR.1)[p] =
            oR.1[p - (oQ.1 ++ pad).length]
          exact List.getElem_append_right (by rw [hfirst]; exact htail)
        have htakeQ : (t.take p).take (Q.rounds κ) = oQ.1 := by
          rw [htakeTail]
          rw [← hQlen]
          simp
        have htakeR : (t.take p).drop (Q.evenRounds κ) = oR.1.take pR := by
          rw [htakeTail]
          rw [← hfirst]
          simp
        have hmodEven : Q.evenRounds κ % 2 = 0 :=
          by
            unfold evenRounds
            rcases Nat.mod_two_eq_zero_or_one (Q.rounds κ) with h | h <;> omega
        have hparity : p % 2 = pR % 2 := by
          dsimp [pR]
          rw [hfirst]
          omega
        have hRrounds : pR < R.rounds κ := by
          calc
            pR < oR.1.length := hidxR
            _ = R.rounds κ := hRlen
        have hRidx : pR < (R.transcript κ oQ.2.1 oQ.2.2
            (rA.drop (Q.coinsA κ)) (rB.drop (Q.coinsB κ))).length := by
          rw [length_transcript]
          exact hRrounds
        have hRbit : oR.1[pR] =
            if pR % 2 = 0 then R.msgA κ oQ.2.1 (rA.drop (Q.coinsA κ))
              ((R.transcript κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ))
                (rB.drop (Q.coinsB κ))).take pR)
            else R.msgB κ oQ.2.2 (rB.drop (Q.coinsB κ))
              ((R.transcript κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ))
                (rB.drop (Q.coinsB κ))).take pR) := by
          change (R.transcript κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ))
            (rB.drop (Q.coinsB κ)))[pR] = _
          exact getElem_transcript R κ oQ.2.1 oQ.2.2
            (rA.drop (Q.coinsA κ)) (rB.drop (Q.coinsB κ)) pR hRidx
        calc
          t[p] = oR.1[pR] := hgetTail
          _ = if pR % 2 = 0 then R.msgA κ oQ.2.1 (rA.drop (Q.coinsA κ))
                ((R.transcript κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ))
                  (rB.drop (Q.coinsB κ))).take pR)
              else R.msgB κ oQ.2.2 (rB.drop (Q.coinsB κ))
                ((R.transcript κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ))
                  (rB.drop (Q.coinsB κ))).take pR) := hRbit
          _ = if p % 2 = 0 then (Q.seq R).msgA κ xA rA (t.take p)
              else (Q.seq R).msgB κ xB rB (t.take p) := by
            rw [hparity]
            have hbefore : ¬ (t.take p).length < Q.rounds κ := by
              rw [htakeLen]
              omega
            have hafter : ¬ (t.take p).length < Q.evenRounds κ := by
              rw [htakeLen]
              omega
            by_cases heven : pR % 2 = 0
            · simp only [ite_eq_left heven]
              change R.msgA κ oQ.2.1 (rA.drop (Q.coinsA κ))
                  ((R.transcript κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ))
                    (rB.drop (Q.coinsB κ))).take pR) =
                (if (t.take p).length < Q.rounds κ then
                  Q.msgA κ xA (rA.take (Q.coinsA κ)) (t.take p)
                else if (t.take p).length < Q.evenRounds κ then false
                else R.msgA κ
                  (Q.outA κ xA (rA.take (Q.coinsA κ)) ((t.take p).take (Q.rounds κ)))
                  (rA.drop (Q.coinsA κ)) ((t.take p).drop (Q.evenRounds κ)))
              rw [ite_eq_right hbefore, ite_eq_right hafter]
              rw [htakeQ, htakeR, hoQA]
              rfl
            · simp only [ite_eq_right heven]
              change R.msgB κ oQ.2.2 (rB.drop (Q.coinsB κ))
                  ((R.transcript κ oQ.2.1 oQ.2.2 (rA.drop (Q.coinsA κ))
                    (rB.drop (Q.coinsB κ))).take pR) =
                (if (t.take p).length < Q.rounds κ then
                  Q.msgB κ xB (rB.take (Q.coinsB κ)) (t.take p)
                else if (t.take p).length < Q.evenRounds κ then false
                else R.msgB κ
                  (Q.outB κ xB (rB.take (Q.coinsB κ)) ((t.take p).take (Q.rounds κ)))
                  (rB.drop (Q.coinsB κ)) ((t.take p).drop (Q.evenRounds κ)))
              rw [ite_eq_right hbefore, ite_eq_right hafter]
              rw [htakeQ, htakeR, hoQB]
              rfl
  have htranscript : (Q.seq R).transcript κ xA xB rA rB = t :=
    transcript_eq_of_spec htlen hbit
  have htakeAll : t.take (Q.rounds κ) = oQ.1 := by
    change (oQ.1 ++ pad ++ oR.1).take (Q.rounds κ) = oQ.1
    rw [List.append_assoc]
    rw [List.take_append_of_le_length (by rw [hQlen])]
    simp [hQlen]
  have hdropAll : t.drop (Q.evenRounds κ) = oR.1 := by
    change ((oQ.1 ++ pad) ++ oR.1).drop (Q.evenRounds κ) = oR.1
    rw [← hfirst]
    simp
  have houtA : (Q.seq R).outA κ xA rA t = oR.2.1 := by
    dsimp only [seq]
    rw [htakeAll, hdropAll]
    rfl
  have houtB : (Q.seq R).outB κ xB rB t = oR.2.2 := by
    dsimp only [seq]
    rw [htakeAll, hdropAll]
    rfl
  change ((Q.seq R).transcript κ xA xB rA rB,
      (Q.seq R).outA κ xA rA ((Q.seq R).transcript κ xA xB rA rB),
      (Q.seq R).outB κ xB rB ((Q.seq R).transcript κ xA xB rA rB)) =
    (t, oR.2.1, oR.2.2)
  rw [htranscript, houtA, houtB]

/-- The padded number of rounds is even. -/
theorem even_evenRounds (Q : AltProtocol) (κ : ℕ) : 2 ∣ Q.evenRounds κ := by
  unfold evenRounds
  rcases Nat.mod_two_eq_zero_or_one (Q.rounds κ) with h | h <;> omega

/-- Sequential composition preserves polynomial time. -/
theorem isPoly_seq {Q R : AltProtocol} (hQ : Q.IsPoly) (hR : R.IsPoly) : (Q.seq R).IsPoly := by
  rcases hQ with ⟨hQrounds, hQcoinsA, hQcoinsB, hQmsgA, hQmsgB, hQoutA, hQoutB⟩
  rcases hR with ⟨hRrounds, hRcoinsA, hRcoinsB, hRmsgA, hRmsgB, hRoutA, hRoutB⟩
  let γ := ℕ × (List Bool × (List Bool × List Bool))
  let encInput : γ ↪ List Bool := encPartyIn
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime (fun p : γ => p.1)
      encInput Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.1)
      encPartyIn Turing.MultiTapeTM.encUnary
    fun_prop
  have hx : Turing.MultiTapeTM.ComputableInPolyTime (fun p : γ => p.2.1)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hr : Turing.MultiTapeTM.ComputableInPolyTime (fun p : γ => p.2.2.1)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have ht : Turing.MultiTapeTM.ComputableInPolyTime (fun p : γ => p.2.2.2)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hQrounds' := hQrounds.comp hκ
  have hQcoinsA' := hQcoinsA.comp hκ
  have hQcoinsB' := hQcoinsB.comp hκ
  have hQeven : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => Q.evenRounds κ) Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => Q.rounds κ + Q.rounds κ % 2)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      hQrounds (Turing.MultiTapeTM.ComputableInPolyTime.unary_mod' hQrounds
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
  have hQeven' := hQeven.comp hκ
  have hrATakeQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => p.2.2.1.take (Q.coinsA p.1)) encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hr hQcoinsA'
  have hrADropQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => p.2.2.1.drop (Q.coinsA p.1)) encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hr hQcoinsA'
  have hrBTakeQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => p.2.2.1.take (Q.coinsB p.1)) encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hr hQcoinsB'
  have hrBDropQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => p.2.2.1.drop (Q.coinsB p.1)) encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hr hQcoinsB'
  have htTakeQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => p.2.2.2.take (Q.rounds p.1)) encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput ht hQrounds'
  have htDropQeven : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => p.2.2.2.drop (Q.evenRounds p.1)) encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput ht hQeven'
  have htLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => (p.2.2.2).length) encInput Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp ht
  have hQargA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => (p.1, (p.2.1, (p.2.2.1.take (Q.coinsA p.1), p.2.2.2))))
      encInput encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := encPartyIn) hκ
      (Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := Cslib.Crypto.encBitsTriple) hx
        (Turing.MultiTapeTM.ComputableInPolyTime.pair
          (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          hrATakeQ ht))
  have hQargB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => (p.1, (p.2.1, (p.2.2.1.take (Q.coinsB p.1), p.2.2.2))))
      encInput encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := encPartyIn) hκ
      (Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := Cslib.Crypto.encBitsTriple) hx
        (Turing.MultiTapeTM.ComputableInPolyTime.pair
          (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          hrBTakeQ ht))
  have hQargOutA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => (p.1, (p.2.1,
        (p.2.2.1.take (Q.coinsA p.1), p.2.2.2.take (Q.rounds p.1)))))
      encInput encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := encPartyIn) hκ
      (Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := Cslib.Crypto.encBitsTriple) hx
        (Turing.MultiTapeTM.ComputableInPolyTime.pair
          (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          hrATakeQ htTakeQ))
  have hQargOutB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => (p.1, (p.2.1,
        (p.2.2.1.take (Q.coinsB p.1), p.2.2.2.take (Q.rounds p.1)))))
      encInput encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := encPartyIn) hκ
      (Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := Cslib.Crypto.encBitsTriple) hx
        (Turing.MultiTapeTM.ComputableInPolyTime.pair
          (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          hrBTakeQ htTakeQ))
  have hQoutA' := hQoutA.comp hQargOutA
  have hQoutB' := hQoutB.comp hQargOutB
  have hRargA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => (p.1,
        (Q.outA p.1 p.2.1 (p.2.2.1.take (Q.coinsA p.1))
          (p.2.2.2.take (Q.rounds p.1)),
         (p.2.2.1.drop (Q.coinsA p.1), p.2.2.2.drop (Q.evenRounds p.1)))))
      encInput encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := encPartyIn) hκ
      (Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := Cslib.Crypto.encBitsTriple) hQoutA'
        (Turing.MultiTapeTM.ComputableInPolyTime.pair
          (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          hrADropQ htDropQeven))
  have hRargB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => (p.1,
        (Q.outB p.1 p.2.1 (p.2.2.1.take (Q.coinsB p.1))
          (p.2.2.2.take (Q.rounds p.1)),
         (p.2.2.1.drop (Q.coinsB p.1), p.2.2.2.drop (Q.evenRounds p.1)))))
      encInput encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := encPartyIn) hκ
      (Turing.MultiTapeTM.ComputableInPolyTime.pair (enc := Cslib.Crypto.encBitsTriple) hQoutB'
        (Turing.MultiTapeTM.ComputableInPolyTime.pair
          (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          hrBDropQ htDropQeven))
  have hmsgAfirst := hQmsgA.comp hQargA
  have hmsgBfirst := hQmsgB.comp hQargB
  have hmsgAsecond := hRmsgA.comp hRargA
  have hmsgBsecond := hRmsgB.comp hRargB
  have hcondAQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => decide (p.2.2.2.length < Q.rounds p.1)) encInput Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' htLen hQrounds'
  have hcondAEven : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => decide (p.2.2.2.length < Q.evenRounds p.1))
      encInput Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' htLen hQeven'
  have hcondBQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => decide (p.2.2.2.length < Q.rounds p.1)) encInput Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' htLen hQrounds'
  have hcondBEven : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => decide (p.2.2.2.length < Q.evenRounds p.1))
      encInput Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' htLen hQeven'
  have hfalse : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : γ => false) encInput Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.const false
  have hmsgA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => if p.2.2.2.length < Q.rounds p.1 then
        Q.msgA p.1 p.2.1 (p.2.2.1.take (Q.coinsA p.1)) p.2.2.2
      else if p.2.2.2.length < Q.evenRounds p.1 then false
      else R.msgA p.1 (Q.outA p.1 p.2.1 (p.2.2.1.take (Q.coinsA p.1))
        (p.2.2.2.take (Q.rounds p.1))) (p.2.2.1.drop (Q.coinsA p.1))
        (p.2.2.2.drop (Q.evenRounds p.1))) encInput Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hcondAQ hmsgAfirst
      (Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hcondAEven hfalse hmsgAsecond)
  have hmsgB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => if p.2.2.2.length < Q.rounds p.1 then
        Q.msgB p.1 p.2.1 (p.2.2.1.take (Q.coinsB p.1)) p.2.2.2
      else if p.2.2.2.length < Q.evenRounds p.1 then false
      else R.msgB p.1 (Q.outB p.1 p.2.1 (p.2.2.1.take (Q.coinsB p.1))
        (p.2.2.2.take (Q.rounds p.1))) (p.2.2.1.drop (Q.coinsB p.1))
        (p.2.2.2.drop (Q.evenRounds p.1))) encInput Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hcondBQ hmsgBfirst
      (Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hcondBEven hfalse hmsgBsecond)
  have houtA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => R.outA p.1
        (Q.outA p.1 p.2.1 (p.2.2.1.take (Q.coinsA p.1))
          (p.2.2.2.take (Q.rounds p.1)))
        (p.2.2.1.drop (Q.coinsA p.1)) (p.2.2.2.drop (Q.evenRounds p.1)))
      encInput Turing.MultiTapeTM.encBits := hRoutA.comp hRargA
  have houtB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => R.outB p.1
        (Q.outB p.1 p.2.1 (p.2.2.1.take (Q.coinsB p.1))
          (p.2.2.2.take (Q.rounds p.1)))
        (p.2.2.1.drop (Q.coinsB p.1)) (p.2.2.2.drop (Q.evenRounds p.1)))
      encInput Turing.MultiTapeTM.encBits := hRoutB.comp hRargB
  change (Q.seq R).IsPoly
  exact ⟨Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hQeven hRrounds,
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hQcoinsA hRcoinsA,
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hQcoinsB hRcoinsB,
    hmsgA, hmsgB, houtA, houtB⟩

private theorem execute_seq_uniformList_split_bind {α : Type*} (n₁ n₂ : ℕ)
    (f : List Bool → List Bool → PMF α) :
    (Cslib.BitString.uniformList (n₁ + n₂)).bind
        (fun tape => f (tape.take n₁) (tape.drop n₁)) =
      (Cslib.BitString.uniformList n₁).bind fun s₁ =>
        (Cslib.BitString.uniformList n₂).bind fun s₂ => f s₁ s₂ := by
  calc
    _ = ((Cslib.BitString.uniformList (n₁ + n₂)).map
        (fun tape => (tape.take n₁, tape.drop n₁))).bind (fun p => f p.1 p.2) := by
      rw [PMF.bind_map]
      rfl
    _ = ((Cslib.BitString.uniformList n₁).bind fun s₁ =>
        (Cslib.BitString.uniformList n₂).map fun s₂ => (s₁, s₂)).bind
          (fun p => f p.1 p.2) := by
      rw [Cslib.BitString.uniformList_map_split n₁ n₂ Prod.mk]
    _ = _ := by
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

private theorem execute_seq_uniform_four
    {α : Type*} (nA₁ nA₂ nB₁ nB₂ : ℕ)
    (f : List Bool → List Bool → List Bool → List Bool → PMF α) :
    ((Cslib.BitString.uniformList (nA₁ + nA₂)).bind fun tapeA =>
      (Cslib.BitString.uniformList (nB₁ + nB₂)).bind fun tapeB =>
        f (tapeA.take nA₁) (tapeA.drop nA₁) (tapeB.take nB₁) (tapeB.drop nB₁)) =
      ((Cslib.BitString.uniformList nA₁).bind fun a₁ =>
        (Cslib.BitString.uniformList nB₁).bind fun b₁ =>
          (Cslib.BitString.uniformList nA₂).bind fun a₂ =>
            (Cslib.BitString.uniformList nB₂).bind fun b₂ => f a₁ a₂ b₁ b₂) := by
  calc
    _ = (Cslib.BitString.uniformList nA₁).bind fun a₁ =>
        (Cslib.BitString.uniformList nA₂).bind fun a₂ =>
          (Cslib.BitString.uniformList (nB₁ + nB₂)).bind fun tapeB =>
            f a₁ a₂ (tapeB.take nB₁) (tapeB.drop nB₁) := by
      exact execute_seq_uniformList_split_bind nA₁ nA₂ fun a₁ a₂ =>
        (Cslib.BitString.uniformList (nB₁ + nB₂)).bind fun tapeB =>
          f a₁ a₂ (tapeB.take nB₁) (tapeB.drop nB₁)
    _ = (Cslib.BitString.uniformList nA₁).bind fun a₁ =>
        (Cslib.BitString.uniformList nA₂).bind fun a₂ =>
          (Cslib.BitString.uniformList nB₁).bind fun b₁ =>
            (Cslib.BitString.uniformList nB₂).bind fun b₂ => f a₁ a₂ b₁ b₂ := by
      apply congrArg (fun h => (Cslib.BitString.uniformList nA₁).bind h)
      funext a₁
      apply congrArg (fun h => (Cslib.BitString.uniformList nA₂).bind h)
      funext a₂
      exact execute_seq_uniformList_split_bind nB₁ nB₂ fun b₁ b₂ => f a₁ a₂ b₁ b₂
    _ = _ := by
      apply congrArg (fun h => (Cslib.BitString.uniformList nA₁).bind h)
      funext a₁
      exact PMF.bind_comm (Cslib.BitString.uniformList nA₂)
        (Cslib.BitString.uniformList nB₁) fun a₂ b₁ =>
          (Cslib.BitString.uniformList nB₂).bind fun b₂ => f a₁ a₂ b₁ b₂

/-- The execution of `Q.seq R` draws four independent uniform coin words, runs `Q` on the first
two and then `R` on the other two with the outputs of `Q` as private inputs. -/
theorem execute_seq (Q R : AltProtocol) (κ : ℕ) :
    (Q.seq R).toKeyExchange.execute κ =
      (Cslib.BitString.uniformList (Q.coinsA κ)).bind fun rA₁ =>
      (Cslib.BitString.uniformList (Q.coinsB κ)).bind fun rB₁ =>
      (Cslib.BitString.uniformList (R.coinsA κ)).bind fun rA₂ =>
      (Cslib.BitString.uniformList (R.coinsB κ)).bind fun rB₂ =>
        let oQ := Q.run κ [] [] rA₁ rB₁
        let oR := R.run κ oQ.2.1 oQ.2.2 rA₂ rB₂
        PMF.pure ⟨oQ.1 ++ List.replicate (Q.rounds κ % 2) false ++ oR.1, oR.2.1, oR.2.2⟩ := by
  simp only [toKeyExchange, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure]
  simp only [run_seq]
  exact execute_seq_uniform_four (Q.coinsA κ) (R.coinsA κ)
    (Q.coinsB κ) (R.coinsB κ) fun rA₁ rA₂ rB₁ rB₂ =>
      let oQ := Q.run κ [] [] rA₁ rB₁
      let oR := R.run κ oQ.2.1 oQ.2.2 rA₂ rB₂
      PMF.pure
        (⟨oQ.1 ++ List.replicate (Q.rounds κ % 2) false ++ oR.1, oR.2.1, oR.2.2⟩ :
          Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))

/-- `N κ` sequential copies of `Q`, each padded to an even number of rounds; copy `i` uses the
`i`-th coin rows of both parties and empty private inputs, and each party outputs the
concatenation of its outputs in the copies. -/
def power (Q : AltProtocol) (N : ℕ → ℕ) : AltProtocol where
  rounds κ := N κ * Q.evenRounds κ
  coinsA κ := N κ * Q.coinsA κ
  coinsB κ := N κ * Q.coinsB κ
  msgA κ _ r t :=
    if t.length % Q.evenRounds κ < Q.rounds κ then
      Q.msgA κ [] (Cslib.BitString.listRow (Q.coinsA κ) (t.length / Q.evenRounds κ) r)
        (t.drop (t.length / Q.evenRounds κ * Q.evenRounds κ))
    else false
  msgB κ _ r t :=
    if t.length % Q.evenRounds κ < Q.rounds κ then
      Q.msgB κ [] (Cslib.BitString.listRow (Q.coinsB κ) (t.length / Q.evenRounds κ) r)
        (t.drop (t.length / Q.evenRounds κ * Q.evenRounds κ))
    else false
  outA κ _ r t := (List.range (N κ)).flatMap fun i =>
    Q.outA κ [] (Cslib.BitString.listRow (Q.coinsA κ) i r)
      ((t.drop (i * Q.evenRounds κ)).take (Q.rounds κ))
  outB κ _ r t := (List.range (N κ)).flatMap fun i =>
    Q.outB κ [] (Cslib.BitString.listRow (Q.coinsB κ) i r)
      ((t.drop (i * Q.evenRounds κ)).take (Q.rounds κ))

private theorem run_power_flatMap_split {α : Type} (b : ℕ → List α) (n i : ℕ)
    (hi : i < n) :
    (List.range n).flatMap b =
      (List.range i).flatMap b ++ b i ++
        (List.range (n - i - 1)).flatMap (fun j => b (i + 1 + j)) := by
  have hN : n = i + 1 + (n - i - 1) := by omega
  have hrange : List.range n = List.range (i + 1) ++
      List.map (fun j => i + 1 + j) (List.range (n - i - 1)) := by
    conv_lhs => rw [hN, List.range_add]
  rw [hrange, List.flatMap_append, List.range_succ, List.flatMap_append]
  simp [List.flatMap_map, List.append_assoc]

private theorem run_power_transcript_length (Q : AltProtocol) (κ : ℕ)
    (xA xB rA rB : List Bool) :
    (Q.transcript κ xA xB rA rB).length = Q.rounds κ := by
  unfold transcript
  let step : List Bool → ℕ → List Bool := fun t i =>
    t ++ [if i % 2 = 0 then Q.msgA κ xA rA t else Q.msgB κ xB rB t]
  have hlen : ∀ n, ((List.range n).foldl step []).length = n := by
    intro n
    induction n with
    | zero => simp [step]
    | succ n ih =>
        rw [List.range_succ, List.foldl_append]
        simp [step, ih]
  exact hlen _

private theorem run_power_transcript_eq_of_spec {Q : AltProtocol} {κ : ℕ}
    {xA xB rA rB t : List Bool}
    (hlen : t.length = Q.rounds κ)
    (hbit : ∀ (p : ℕ) (hp : p < t.length), t[p] =
      if p % 2 = 0 then Q.msgA κ xA rA (t.take p) else Q.msgB κ xB rB (t.take p)) :
    Q.transcript κ xA xB rA rB = t := by
  have htake : ∀ p, p ≤ t.length → (Q.transcript κ xA xB rA rB).take p = t.take p := by
    intro p
    induction p with
    | zero => intro _; simp
    | succ p ih =>
        intro hp
        have hpLt : p < t.length := by omega
        have hprev : (Q.transcript κ xA xB rA rB).take p = t.take p := ih (by omega)
        have htrLt : p < (Q.transcript κ xA xB rA rB).length := by
          rw [run_power_transcript_length]
          simpa [hlen] using hpLt
        have hbitActual := getElem_transcript Q κ xA xB rA rB p htrLt
        have hbitEq : (Q.transcript κ xA xB rA rB)[p] = t[p] := by
          calc
            _ = if p % 2 = 0 then Q.msgA κ xA rA
                ((Q.transcript κ xA xB rA rB).take p)
              else Q.msgB κ xB rB ((Q.transcript κ xA xB rA rB).take p) := hbitActual
            _ = if p % 2 = 0 then Q.msgA κ xA rA (t.take p)
              else Q.msgB κ xB rB (t.take p) := by rw [hprev]
            _ = t[p] := (hbit p hpLt).symm
        rw [List.take_add_one, List.take_add_one, hprev,
          List.getElem?_eq_getElem htrLt, List.getElem?_eq_getElem hpLt,
          Option.toList_some, Option.toList_some, hbitEq]
  apply List.ext_getElem
  · calc
      (Q.transcript κ xA xB rA rB).length = Q.rounds κ :=
        run_power_transcript_length Q κ xA xB rA rB
      _ = t.length := hlen.symm
  · intro p hq ht
    have hpref := htake p (Nat.le_of_lt ht)
    have hbitActual := getElem_transcript Q κ xA xB rA rB p hq
    calc
      (Q.transcript κ xA xB rA rB)[p] =
          if p % 2 = 0 then Q.msgA κ xA rA ((Q.transcript κ xA xB rA rB).take p)
          else Q.msgB κ xB rB ((Q.transcript κ xA xB rA rB).take p) := hbitActual
      _ = if p % 2 = 0 then Q.msgA κ xA rA (t.take p)
          else Q.msgB κ xB rB (t.take p) := by rw [hpref]
      _ = t[p] := (hbit p ht).symm

/-- The run of `Q.power N` is the concatenation of the runs of the copies on the coin rows,
with padded transcripts. -/
theorem run_power (Q : AltProtocol) (N : ℕ → ℕ) (κ : ℕ) (xA xB rA rB : List Bool) :
    (Q.power N).run κ xA xB rA rB =
      let o := fun i : ℕ => Q.run κ [] [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
        (Cslib.BitString.listRow (Q.coinsB κ) i rB)
      ((List.range (N κ)).flatMap (fun i => (o i).1 ++ List.replicate (Q.rounds κ % 2) false),
       (List.range (N κ)).flatMap (fun i => (o i).2.1),
       (List.range (N κ)).flatMap (fun i => (o i).2.2)) := by
  let h := Q.evenRounds κ
  by_cases hh : h = 0
  · have hr0 : Q.rounds κ = 0 := by
      dsimp [h, evenRounds] at hh
      omega
    simp [run, power, transcript, evenRounds, hr0]
  · have hhpos : 0 < h := Nat.pos_of_ne_zero hh
    let o : ℕ → Cslib.Kolmogorov.Triple := fun i =>
      Q.run κ [] [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
        (Cslib.BitString.listRow (Q.coinsB κ) i rB)
    let b : ℕ → List Bool := fun i => (o i).1 ++ List.replicate (Q.rounds κ % 2) false
    let t := (List.range (N κ)).flatMap b
    have hoLen (i : ℕ) : (o i).1.length = Q.rounds κ := by
      change (Q.transcript κ [] [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
        (Cslib.BitString.listRow (Q.coinsB κ) i rB)).length = Q.rounds κ
      exact run_power_transcript_length Q κ [] [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
        (Cslib.BitString.listRow (Q.coinsB κ) i rB)
    have hbLen (i : ℕ) : (b i).length = h := by
      simp only [b, List.length_append, List.length_replicate]
      rw [hoLen i]
      rfl
    have hRoundLe : Q.rounds κ ≤ h := by
      dsimp [h, evenRounds]
      omega
    have htLen : t.length = N κ * h := by
      dsimp [t]
      simp [List.length_flatMap, hbLen]
    have hspec : ∀ (p : ℕ) (hp : p < t.length), t[p] =
        if p % 2 = 0 then (Q.power N).msgA κ xA rA (t.take p)
        else (Q.power N).msgB κ xB rB (t.take p) := by
      intro p hp
      have hp' : p < t.length := hp
      let i := p / h
      let j := p % h
      have hi : i < N κ := by
        dsimp [i]
        apply (Nat.div_lt_iff_lt_mul hhpos).2
        simpa [htLen] using hp'
      have hj : j < h := by
        dsimp [j]
        exact Nat.mod_lt p hhpos
      have hdecomp : i * h + j = p := by
        dsimp [i, j]
        simpa [Nat.mul_comm] using (Nat.div_add_mod p h)
      let pre := (List.range i).flatMap b
      let rest := (List.range (N κ - i - 1)).flatMap (fun k => b (i + 1 + k))
      have hsplit : t = pre ++ b i ++ rest := by
        dsimp [t, pre, rest]
        exact run_power_flatMap_split b (N κ) i hi
      have hpreLen : pre.length = i * h := by
        dsimp [pre]
        simp [List.length_flatMap, hbLen]
      have hpLow : pre.length ≤ p := by omega
      have hpHigh : p ≤ (pre ++ b i).length := by
        rw [List.length_append, hpreLen, hbLen i]
        omega
      have hpStrict : p < (pre ++ b i).length := by
        rw [List.length_append, hpreLen, hbLen i]
        omega
      have hsub : p - pre.length = j := by rw [hpreLen]; omega
      have htake : t.take p = pre ++ (b i).take j := by
        rw [hsplit, List.take_append_of_le_length hpHigh, List.take_append]
        rw [List.take_of_length_le hpLow, hsub]
      have hdropPrefix : (t.take p).drop (i * h) = (b i).take j := by
        rw [htake, ← hpreLen]
        simp
      have hjb : j < (b i).length := by rw [hbLen]; exact hj
      have hgetOpt : t[p]? = (b i)[j]? := by
        calc
          t[p]? = ((pre ++ b i) ++ rest)[p]? := by rw [hsplit]
          _ = (pre ++ b i)[p]? := List.getElem?_append_left hpStrict
          _ = (b i)[j]? := by rw [List.getElem?_append_right hpLow, hsub]
      have hget : t[p] = (b i)[j]'hjb := by
        rw [List.getElem?_eq_getElem hp', List.getElem?_eq_getElem hjb] at hgetOpt
        exact Option.some.inj hgetOpt
      have hlenTake : (t.take p).length = p := by
        rw [List.length_take]
        exact Nat.min_eq_left (Nat.le_of_lt hp')
      have hmodTake : (t.take p).length % h = j := by
        rw [hlenTake]
      have hdivTake : (t.take p).length / h = i := by
        rw [hlenTake]
      have hParityMul : (i * h) % 2 = 0 := by
        have heven : h % 2 = 0 := by
          exact Nat.dvd_iff_mod_eq_zero.mp (even_evenRounds Q κ)
        simp [Nat.mul_mod, heven]
      have hParityGeneral : p % 2 = j % 2 := by
        calc
          p % 2 = (i * h + j) % 2 := by rw [← hdecomp]
          _ = ((i * h) % 2 + j % 2) % 2 := by rw [Nat.add_mod]
          _ = j % 2 := by rw [hParityMul]; simp
      by_cases hjRound : j < Q.rounds κ
      · have hjCopy : j < (o i).1.length := by simpa [hoLen i] using hjRound
        have hcopyTake : (b i).take j = (o i).1.take j := by
          change ((o i).1 ++ List.replicate (Q.rounds κ % 2) false).take j = _
          exact List.take_append_of_le_length (Nat.le_of_lt hjCopy)
        have hcopyGet : (b i)[j]'hjb = (o i).1[j]'hjCopy := by
          change ((o i).1 ++ List.replicate (Q.rounds κ % 2) false)[j]'hjb = _
          rw [List.getElem_append_left hjCopy]
        have hjTranscript : j <
            (Q.transcript κ [] [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
              (Cslib.BitString.listRow (Q.coinsB κ) i rB)).length := by
          rw [run_power_transcript_length]
          exact hjRound
        have hmsg := getElem_transcript Q κ [] []
          (Cslib.BitString.listRow (Q.coinsA κ) i rA)
          (Cslib.BitString.listRow (Q.coinsB κ) i rB) j hjTranscript
        have hmsg' : (o i).1[j]'hjCopy =
            if j % 2 = 0 then
              Q.msgA κ [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
                ((o i).1.take j)
            else
              Q.msgB κ [] (Cslib.BitString.listRow (Q.coinsB κ) i rB)
                ((o i).1.take j) := by
          simpa [o, run] using hmsg
        have hpowerRound : (t.take p).length % Q.evenRounds κ < Q.rounds κ := by
          change (t.take p).length % h < Q.rounds κ
          rw [hmodTake]
          exact hjRound
        have hpowerA : (Q.power N).msgA κ xA rA (t.take p) =
            Q.msgA κ [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
              ((o i).1.take j) := by
          change (if (t.take p).length % Q.evenRounds κ < Q.rounds κ then
            Q.msgA κ []
              (Cslib.BitString.listRow (Q.coinsA κ)
                ((t.take p).length / Q.evenRounds κ) rA)
              ((t.take p).drop
                ((t.take p).length / Q.evenRounds κ * Q.evenRounds κ))
            else false) = _
          rw [ite_eq_left hpowerRound, hdivTake, hdropPrefix, hcopyTake]
        have hpowerB : (Q.power N).msgB κ xB rB (t.take p) =
            Q.msgB κ [] (Cslib.BitString.listRow (Q.coinsB κ) i rB)
              ((o i).1.take j) := by
          change (if (t.take p).length % Q.evenRounds κ < Q.rounds κ then
            Q.msgB κ []
              (Cslib.BitString.listRow (Q.coinsB κ)
                ((t.take p).length / Q.evenRounds κ) rB)
              ((t.take p).drop
                ((t.take p).length / Q.evenRounds κ * Q.evenRounds κ))
            else false) = _
          rw [ite_eq_left hpowerRound, hdivTake, hdropPrefix, hcopyTake]
        have hpowerSpec :
            (if p % 2 = 0 then (Q.power N).msgA κ xA rA (t.take p)
              else (Q.power N).msgB κ xB rB (t.take p)) =
            (if j % 2 = 0 then
              Q.msgA κ [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
                ((o i).1.take j)
            else
              Q.msgB κ [] (Cslib.BitString.listRow (Q.coinsB κ) i rB)
                ((o i).1.take j)) := by
          rw [hParityGeneral]
          by_cases hje : j % 2 = 0 <;> simp [hje, hpowerA, hpowerB]
        rw [hget, hpowerSpec, hcopyGet]
        exact hmsg'
      · have hRoundOdd : Q.rounds κ % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (Q.rounds κ) with heven | hodd
          · have : h = Q.rounds κ := by simp [h, evenRounds, heven]
            omega
          · exact hodd
        have hjEq : j = Q.rounds κ := by
          have hhEq : h = Q.rounds κ + 1 := by simp [h, evenRounds, hRoundOdd]
          omega
        have hParityOdd : p % 2 = 1 := by
          rw [hParityGeneral, hjEq, hRoundOdd]
        have hcopyOpt : (b i)[j]? = some false := by
          change ((o i).1 ++ List.replicate (Q.rounds κ % 2) false)[j]? = some false
          rw [List.getElem?_append_right (by rw [hoLen i]; omega)]
          have hjTail : j - (o i).1.length = 0 := by rw [hoLen i]; omega
          rw [hjTail]
          simp [hRoundOdd]
        have hcopyGet : (b i)[j]'hjb = false := by
          rw [List.getElem?_eq_getElem hjb] at hcopyOpt
          exact Option.some.inj hcopyOpt
        have hpowerRound : ¬ (t.take p).length % Q.evenRounds κ < Q.rounds κ := by
          change ¬ (t.take p).length % h < Q.rounds κ
          rw [hmodTake]
          exact hjRound
        have hpowerAFalse : (Q.power N).msgA κ xA rA (t.take p) = false := by
          change (if (t.take p).length % Q.evenRounds κ < Q.rounds κ then
            Q.msgA κ []
              (Cslib.BitString.listRow (Q.coinsA κ)
                ((t.take p).length / Q.evenRounds κ) rA)
              ((t.take p).drop
                ((t.take p).length / Q.evenRounds κ * Q.evenRounds κ))
            else false) = false
          rw [ite_eq_right hpowerRound]
        have hpowerBFalse : (Q.power N).msgB κ xB rB (t.take p) = false := by
          change (if (t.take p).length % Q.evenRounds κ < Q.rounds κ then
            Q.msgB κ []
              (Cslib.BitString.listRow (Q.coinsB κ)
                ((t.take p).length / Q.evenRounds κ) rB)
              ((t.take p).drop
                ((t.take p).length / Q.evenRounds κ * Q.evenRounds κ))
            else false) = false
          rw [ite_eq_right hpowerRound]
        have hpowerFalse :
            (if p % 2 = 0 then (Q.power N).msgA κ xA rA (t.take p)
              else (Q.power N).msgB κ xB rB (t.take p)) = false := by
          rw [hParityOdd]
          simp [hpowerBFalse]
        rw [hget, hpowerFalse, hcopyGet]
    have hTranscript : (Q.power N).transcript κ xA xB rA rB = t := by
      apply run_power_transcript_eq_of_spec
      · simpa [power, h] using htLen
      · exact hspec
    change
      ((Q.power N).transcript κ xA xB rA rB,
       (Q.power N).outA κ xA rA ((Q.power N).transcript κ xA xB rA rB),
       (Q.power N).outB κ xB rB ((Q.power N).transcript κ xA xB rA rB)) =
      (t, (List.range (N κ)).flatMap (fun i => (o i).2.1),
       (List.range (N κ)).flatMap (fun i => (o i).2.2))
    rw [hTranscript]
    change
      (t, (List.range (N κ)).flatMap (fun i =>
        Q.outA κ [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
          ((t.drop (i * Q.evenRounds κ)).take (Q.rounds κ))),
       (List.range (N κ)).flatMap (fun i =>
        Q.outB κ [] (Cslib.BitString.listRow (Q.coinsB κ) i rB)
          ((t.drop (i * Q.evenRounds κ)).take (Q.rounds κ)))) =
      (t, (List.range (N κ)).flatMap (fun i => (o i).2.1),
       (List.range (N κ)).flatMap (fun i => (o i).2.2))
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply List.flatMap_congr
        intro i hi
        have hi' : i < N κ := by simpa using hi
        have hrow : Cslib.BitString.listRow h i t = b i := by
          dsimp [t]
          have hrow0 := Cslib.BitString.listRow_flatMap_append b (List.range (N κ))
            (by intro a _; exact hbLen a) [] i (by simpa using hi')
          rw [List.getElem_range (by simpa using hi')] at hrow0
          simpa only [List.append_nil] using hrow0
        have hdropLen : h ≤ (t.drop (i * h)).length := by
          rw [List.length_drop, htLen]
          have hm := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hi')
          rw [Nat.succ_mul] at hm
          omega
        have hchunk : (t.drop (i * h)).take h = b i := by
          simpa only [Cslib.BitString.listRow, List.take_append_of_le_length hdropLen] using hrow
        have hchunkRound : (t.drop (i * h)).take (Q.rounds κ) = (o i).1 := by
          calc
            (t.drop (i * h)).take (Q.rounds κ) =
                ((t.drop (i * h)).take h).take (Q.rounds κ) := by
                  rw [List.take_take, Nat.min_eq_left hRoundLe]
            _ = (b i).take (Q.rounds κ) := by rw [hchunk]
            _ = (o i).1 := by
              change ((o i).1 ++ List.replicate (Q.rounds κ % 2) false).take
                (Q.rounds κ) = _
              rw [List.take_append_of_le_length (by rw [hoLen i])]
              exact List.take_of_length_le (Nat.le_of_eq (hoLen i))
        change Q.outA κ [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)
          ((t.drop (i * Q.evenRounds κ)).take (Q.rounds κ)) =
          Q.outA κ [] (Cslib.BitString.listRow (Q.coinsA κ) i rA) ((o i).1)
        simpa [h] using congrArg
          (Q.outA κ [] (Cslib.BitString.listRow (Q.coinsA κ) i rA)) hchunkRound
      · apply List.flatMap_congr
        intro i hi
        have hi' : i < N κ := by simpa using hi
        have hrow : Cslib.BitString.listRow h i t = b i := by
          dsimp [t]
          have hrow0 := Cslib.BitString.listRow_flatMap_append b (List.range (N κ))
            (by intro a _; exact hbLen a) [] i (by simpa using hi')
          rw [List.getElem_range (by simpa using hi')] at hrow0
          simpa only [List.append_nil] using hrow0
        have hdropLen : h ≤ (t.drop (i * h)).length := by
          rw [List.length_drop, htLen]
          have hm := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hi')
          rw [Nat.succ_mul] at hm
          omega
        have hchunk : (t.drop (i * h)).take h = b i := by
          simpa only [Cslib.BitString.listRow, List.take_append_of_le_length hdropLen] using hrow
        have hchunkRound : (t.drop (i * h)).take (Q.rounds κ) = (o i).1 := by
          calc
            (t.drop (i * h)).take (Q.rounds κ) =
                ((t.drop (i * h)).take h).take (Q.rounds κ) := by
                  rw [List.take_take, Nat.min_eq_left hRoundLe]
            _ = (b i).take (Q.rounds κ) := by rw [hchunk]
            _ = (o i).1 := by
              change ((o i).1 ++ List.replicate (Q.rounds κ % 2) false).take
                (Q.rounds κ) = _
              rw [List.take_append_of_le_length (by rw [hoLen i])]
              exact List.take_of_length_le (Nat.le_of_eq (hoLen i))
        change Q.outB κ [] (Cslib.BitString.listRow (Q.coinsB κ) i rB)
          ((t.drop (i * Q.evenRounds κ)).take (Q.rounds κ)) =
          Q.outB κ [] (Cslib.BitString.listRow (Q.coinsB κ) i rB) ((o i).1)
        simpa [h] using congrArg
          (Q.outB κ [] (Cslib.BitString.listRow (Q.coinsB κ) i rB)) hchunkRound

/-- Polynomially many copies of a polynomial-time protocol form a polynomial-time protocol. -/
theorem isPoly_power {Q : AltProtocol} (hQ : Q.IsPoly)
    {N : ℕ → ℕ} (hN : Turing.MultiTapeTM.ComputableInPolyTime N
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    (Q.power N).IsPoly := by
  rcases hQ with ⟨hRounds, hCoinsA, hCoinsB, hMsgA, hMsgB, hOutA, hOutB⟩
  have hEven : Turing.MultiTapeTM.ComputableInPolyTime Q.evenRounds encUnary encUnary := by
    unfold evenRounds
    exact ComputableInPolyTime.unary_add' hRounds
      (ComputableInPolyTime.unary_mod.comp (hRounds.prod (ComputableInPolyTime.const 2)))
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.1) encPartyIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hCoins : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.1)
      encPartyIn encBits := by fun_prop
  have hTranscript : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2)
      encPartyIn encBits := by fun_prop
  have hRoundsP := hRounds.comp hκ
  have hEvenP := hEven.comp hκ
  have hCoinsAP := hCoinsA.comp hκ
  have hCoinsBP := hCoinsB.comp hκ
  have hTranscriptLength := ComputableInPolyTime.length_bits.comp hTranscript
  have hRoundIndex : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        p.2.2.2.length / Q.evenRounds p.1) encPartyIn encUnary :=
    ComputableInPolyTime.unary_div' hTranscriptLength hEvenP
  have hRowA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        Cslib.BitString.listRow (Q.coinsA p.1) (p.2.2.2.length / Q.evenRounds p.1) p.2.2.1)
      encPartyIn encBits := by
    unfold Cslib.BitString.listRow
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsDropWithInput hCoins
          (ComputableInPolyTime.unary_mul' hRoundIndex hCoinsAP))
        ((ComputableInPolyTime.bitsReplicate false).comp hCoinsAP)) hCoinsAP
  have hRowB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        Cslib.BitString.listRow (Q.coinsB p.1) (p.2.2.2.length / Q.evenRounds p.1) p.2.2.1)
      encPartyIn encBits := by
    unfold Cslib.BitString.listRow
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsDropWithInput hCoins
          (ComputableInPolyTime.unary_mul' hRoundIndex hCoinsBP))
        ((ComputableInPolyTime.bitsReplicate false).comp hCoinsBP)) hCoinsBP
  have hSuffix : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        p.2.2.2.drop (p.2.2.2.length / Q.evenRounds p.1 * Q.evenRounds p.1))
      encPartyIn encBits :=
    ComputableInPolyTime.bitsDropWithInput hTranscript
      (ComputableInPolyTime.unary_mul' hRoundIndex hEvenP)
  have hCondition : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        decide (p.2.2.2.length % Q.evenRounds p.1 < Q.rounds p.1))
      encPartyIn encBool :=
    ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.unary_mod' hTranscriptLength hEvenP) hRoundsP
  let msgArgsA : (ℕ × (List Bool × (List Bool × List Bool))) →
      (ℕ × (List Bool × (List Bool × List Bool))) := fun p =>
    Prod.mk p.1 (Prod.mk ([] : List Bool) (Prod.mk
      (Cslib.BitString.listRow (Q.coinsA p.1)
        (p.2.2.2.length / Q.evenRounds p.1) p.2.2.1)
      (p.2.2.2.drop (p.2.2.2.length / Q.evenRounds p.1 * Q.evenRounds p.1))))
  have hMsgArgsA : Turing.MultiTapeTM.ComputableInPolyTime
      msgArgsA encPartyIn encPartyIn := by
    exact hκ.prod ((ComputableInPolyTime.const ([] : List Bool)).prod (hRowA.prod hSuffix))
  let msgArgsB : (ℕ × (List Bool × (List Bool × List Bool))) →
      (ℕ × (List Bool × (List Bool × List Bool))) := fun p =>
    Prod.mk p.1 (Prod.mk ([] : List Bool) (Prod.mk
      (Cslib.BitString.listRow (Q.coinsB p.1)
        (p.2.2.2.length / Q.evenRounds p.1) p.2.2.1)
      (p.2.2.2.drop (p.2.2.2.length / Q.evenRounds p.1 * Q.evenRounds p.1))))
  have hMsgArgsB : Turing.MultiTapeTM.ComputableInPolyTime
      msgArgsB encPartyIn encPartyIn := by
    exact hκ.prod ((ComputableInPolyTime.const ([] : List Bool)).prod (hRowB.prod hSuffix))
  have hValueA := hMsgA.comp hMsgArgsA
  have hValueB := hMsgB.comp hMsgArgsB
  unfold IsPoly power
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ComputableInPolyTime.unary_mul' hN hEven
  · exact ComputableInPolyTime.unary_mul' hN hCoinsA
  · exact ComputableInPolyTime.unary_mul' hN hCoinsB
  · simpa only [Function.comp_apply] using hCondition.ite_decide hValueA
      (ComputableInPolyTime.const false)
  · simpa only [Function.comp_apply] using hCondition.ite_decide hValueB
      (ComputableInPolyTime.const false)
  · let party := ℕ × (List Bool × (List Bool × List Bool))
    have hNParty : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : party => N p.1) encPartyIn encUnary := hN.comp hκ
    have hRange := ComputableInPolyTime.range.comp hNParty
    have hParty : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => z.1) (encProd encPartyIn encUnary) encPartyIn :=
      ComputableInPolyTime.fst _ _
    have hIndex : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => z.2) (encProd encPartyIn encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hκ' := hκ.comp hParty
    have hCoins' := hCoins.comp hParty
    have hTranscript' := hTranscript.comp hParty
    have hRounds' := hRounds.comp hκ'
    have hEven' := hEven.comp hκ'
    have hCoinsA' := hCoinsA.comp hκ'
    have hIndexA' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => z.2 * Q.coinsA z.1.1)
        (encProd encPartyIn encUnary) encUnary :=
      ComputableInPolyTime.unary_mul' hIndex hCoinsA'
    have hRowA' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => Cslib.BitString.listRow (Q.coinsA z.1.1) z.2 z.1.2.2.1)
        (encProd encPartyIn encUnary) encBits := by
      unfold Cslib.BitString.listRow
      exact ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsDropWithInput hCoins' hIndexA')
          ((ComputableInPolyTime.bitsReplicate false).comp hCoinsA')) hCoinsA'
    have hStart' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => z.2 * Q.evenRounds z.1.1)
        (encProd encPartyIn encUnary) encUnary :=
      ComputableInPolyTime.unary_mul' hIndex hEven'
    have hTranscriptSegment' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ =>
          (z.1.2.2.2.drop (z.2 * Q.evenRounds z.1.1)).take (Q.rounds z.1.1))
        (encProd encPartyIn encUnary) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hTranscript' hStart') hRounds'
    have hOutArgs' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ =>
          Prod.mk z.1.1 (Prod.mk ([] : List Bool) (Prod.mk
            (Cslib.BitString.listRow (Q.coinsA z.1.1) z.2 z.1.2.2.1)
            ((z.1.2.2.2.drop (z.2 * Q.evenRounds z.1.1)).take (Q.rounds z.1.1)))))
        (encProd encPartyIn encUnary) encPartyIn := by
      exact hκ'.prod ((ComputableInPolyTime.const ([] : List Bool)).prod
        (hRowA'.prod hTranscriptSegment'))
    have hOutValue' := hOutA.comp hOutArgs'
    have hOutMap := ComputableInPolyTime.mapWithInput (encA := encUnary)
      (f := fun (p : party) (i : ℕ) => Q.outA p.1 []
        (Cslib.BitString.listRow (Q.coinsA p.1) i p.2.2.1)
        ((p.2.2.2.drop (i * Q.evenRounds p.1)).take (Q.rounds p.1)))
      hRange hOutValue'
    simpa only [List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def, id_eq] using
      ComputableInPolyTime.bitsFlatten hOutMap
  · let party := ℕ × (List Bool × (List Bool × List Bool))
    have hNParty : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : party => N p.1) encPartyIn encUnary := hN.comp hκ
    have hRange := ComputableInPolyTime.range.comp hNParty
    have hParty : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => z.1) (encProd encPartyIn encUnary) encPartyIn :=
      ComputableInPolyTime.fst _ _
    have hIndex : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => z.2) (encProd encPartyIn encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hκ' := hκ.comp hParty
    have hCoins' := hCoins.comp hParty
    have hTranscript' := hTranscript.comp hParty
    have hRounds' := hRounds.comp hκ'
    have hEven' := hEven.comp hκ'
    have hCoinsB' := hCoinsB.comp hκ'
    have hIndexB' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => z.2 * Q.coinsB z.1.1)
        (encProd encPartyIn encUnary) encUnary :=
      ComputableInPolyTime.unary_mul' hIndex hCoinsB'
    have hRowB' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => Cslib.BitString.listRow (Q.coinsB z.1.1) z.2 z.1.2.2.1)
        (encProd encPartyIn encUnary) encBits := by
      unfold Cslib.BitString.listRow
      exact ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsDropWithInput hCoins' hIndexB')
          ((ComputableInPolyTime.bitsReplicate false).comp hCoinsB')) hCoinsB'
    have hStart' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ => z.2 * Q.evenRounds z.1.1)
        (encProd encPartyIn encUnary) encUnary :=
      ComputableInPolyTime.unary_mul' hIndex hEven'
    have hTranscriptSegment' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ =>
          (z.1.2.2.2.drop (z.2 * Q.evenRounds z.1.1)).take (Q.rounds z.1.1))
        (encProd encPartyIn encUnary) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hTranscript' hStart') hRounds'
    have hOutArgs' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : party × ℕ =>
          Prod.mk z.1.1 (Prod.mk ([] : List Bool) (Prod.mk
            (Cslib.BitString.listRow (Q.coinsB z.1.1) z.2 z.1.2.2.1)
            ((z.1.2.2.2.drop (z.2 * Q.evenRounds z.1.1)).take (Q.rounds z.1.1)))))
        (encProd encPartyIn encUnary) encPartyIn := by
      exact hκ'.prod ((ComputableInPolyTime.const ([] : List Bool)).prod
        (hRowB'.prod hTranscriptSegment'))
    have hOutValue' := hOutB.comp hOutArgs'
    have hOutMap := ComputableInPolyTime.mapWithInput (encA := encUnary)
      (f := fun (p : party) (i : ℕ) => Q.outB p.1 []
        (Cslib.BitString.listRow (Q.coinsB p.1) i p.2.2.1)
        ((p.2.2.2.drop (i * Q.evenRounds p.1)).take (Q.rounds p.1)))
      hRange hOutValue'
    simpa only [List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def, id_eq] using
      ComputableInPolyTime.bitsFlatten hOutMap


private theorem iid_pairLists_eq_pairwise_bind {α γ : Type*} (μ ν : PMF α) (n : ℕ)
    (f : List α → List α → γ) :
    (((Cslib.Probability.PMF.iid μ n).map List.ofFn).bind fun xs =>
      ((Cslib.Probability.PMF.iid ν n).map List.ofFn).map (f xs)) =
    (Cslib.Probability.PMF.iid (μ.bind fun a => ν.map fun b => (a, b)) n).map fun p =>
      f (List.ofFn fun i => (p i).1) (List.ofFn fun i => (p i).2) := by
  classical
  have hp := Cslib.Probability.PMF.piFin_pair (fun _ : Fin n => μ) (fun _ : Fin n => ν)
  rw [Cslib.Probability.PMF.piFin_const μ n, Cslib.Probability.PMF.piFin_const ν n] at hp
  have hmap := congrArg (PMF.map fun z : (Fin n → α) × (Fin n → α) =>
    f (List.ofFn z.1) (List.ofFn z.2)) hp
  rw [Cslib.Probability.PMF.piFin_const (μ.bind fun a => ν.map fun b => (a, b)) n] at hmap
  simpa only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap

private theorem range_flatMap_eq_ofFn_flatten {α : Type*} (n : ℕ) (g : ℕ → List α) :
    (List.range n).flatMap g = (List.ofFn fun i : Fin n => g i.val).flatten := by
  revert g
  induction n with
  | zero => intro g; simp
  | succ n ih =>
      intro g
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [ih (fun j => g (j + 1))]

private def execute_power_one (Q : AltProtocol) (κ : ℕ)
    (ab : List Bool × List Bool) : KeyExchange.Outcome (List Bool) (fun _ => List Bool) :=
  let o := Q.run κ [] [] ab.1 ab.2
  ⟨o.1, o.2.1, o.2.2⟩

private def execute_power_aggregate (Q : AltProtocol) (κ n : ℕ)
    (os : Fin n → KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
    KeyExchange.Outcome (List Bool) (fun _ => List Bool) :=
  let l := List.ofFn os
  ⟨l.flatMap (fun o => o.transcript ++ List.replicate (Q.rounds κ % 2) false),
   l.flatMap (fun o => o.aliceKey), l.flatMap (fun o => o.bobKey)⟩

private def execute_power_rows (Q : AltProtocol) (κ n : ℕ)
    (as bs : List (List Bool)) : KeyExchange.Outcome (List Bool) (fun _ => List Bool) :=
  ⟨(List.range n).flatMap fun i =>
      (execute_power_one Q κ (as.getD i [], bs.getD i [])).transcript ++
        List.replicate (Q.rounds κ % 2) false,
   (List.range n).flatMap fun i =>
      (execute_power_one Q κ (as.getD i [], bs.getD i [])).aliceKey,
   (List.range n).flatMap fun i =>
      (execute_power_one Q κ (as.getD i [], bs.getD i [])).bobKey⟩

private theorem listRows_getD_eq_listRow (n width : ℕ) (word : List Bool)
    {i : ℕ} (hi : i < n) :
    (Cslib.BitString.listRows n width word).getD i [] =
      Cslib.BitString.listRow width i word := by
  simp [Cslib.BitString.listRows, List.getD_eq_getElem?_getD, hi]

private theorem execute_power_rows_eq_aggregate (Q : AltProtocol) (κ n : ℕ)
    (p : Fin n → List Bool × List Bool) :
    execute_power_rows Q κ n
        (List.ofFn fun i => (p i).1) (List.ofFn fun i => (p i).2) =
      execute_power_aggregate Q κ n (fun i => execute_power_one Q κ (p i)) := by
  classical
  apply (KeyExchange.Outcome.mk.injEq _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · simp only [execute_power_one]
    rw [range_flatMap_eq_ofFn_flatten]
    simp only [List.flatMap, List.map_ofFn]
    apply congrArg List.flatten
    congr 1
    funext i
    rw [List.getD_ofFn_eq_dite, List.getD_ofFn_eq_dite]
    simp
  · exact heq_of_eq <| by
      simp only [execute_power_one]
      rw [range_flatMap_eq_ofFn_flatten]
      simp only [List.flatMap, List.map_ofFn]
      apply congrArg List.flatten
      congr 1
      funext i
      rw [List.getD_ofFn_eq_dite, List.getD_ofFn_eq_dite]
      simp
  · exact heq_of_eq <| by
      simp only [execute_power_one]
      rw [range_flatMap_eq_ofFn_flatten]
      simp only [List.flatMap, List.map_ofFn]
      apply congrArg List.flatten
      congr 1
      funext i
      rw [List.getD_ofFn_eq_dite, List.getD_ofFn_eq_dite]
      simp

private theorem power_run_eq_rows (Q : AltProtocol) (N : ℕ → ℕ) (κ : ℕ)
    (rA rB : List Bool) :
    (⟨((Q.power N).run κ [] [] rA rB).1, ((Q.power N).run κ [] [] rA rB).2.1,
      ((Q.power N).run κ [] [] rA rB).2.2⟩ : KeyExchange.Outcome (List Bool) (fun _ => List Bool)) =
      execute_power_rows Q κ (N κ)
        (Cslib.BitString.listRows (N κ) (Q.coinsA κ) rA)
        (Cslib.BitString.listRows (N κ) (Q.coinsB κ) rB) := by
  rw [run_power]
  apply (KeyExchange.Outcome.mk.injEq _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · simp only [execute_power_one]
    apply List.flatMap_congr
    intro i hi
    have hin : i < N κ := List.mem_range.mp hi
    rw [listRows_getD_eq_listRow _ _ _ hin,
      listRows_getD_eq_listRow _ _ _ hin]
  · exact heq_of_eq <| by
      simp only [execute_power_one]
      apply List.flatMap_congr
      intro i hi
      have hin : i < N κ := List.mem_range.mp hi
      rw [listRows_getD_eq_listRow _ _ _ hin,
        listRows_getD_eq_listRow _ _ _ hin]
  · exact heq_of_eq <| by
      simp only [execute_power_one]
      apply List.flatMap_congr
      intro i hi
      have hin : i < N κ := List.mem_range.mp hi
      rw [listRows_getD_eq_listRow _ _ _ hin,
        listRows_getD_eq_listRow _ _ _ hin]

private theorem bind_map_factor {α β γ δ η : Type*}
    (μ : PMF α) (ν : PMF β) (f : α → γ) (g : β → δ)
    (H : γ → δ → η) :
    μ.bind (fun x => ν.map fun y => H (f x) (g y)) =
      (μ.map f).bind (fun x => (ν.map g).map (H x)) := by
  simpa only [PMF.map_comp, Function.comp_def] using
    (PMF.bind_map μ f (fun x => (ν.map g).map (H x))).symm

/-- The execution of `Q.power N` is the image of `N κ` independent executions of `Q` under
concatenation, the transcripts padded to even length. -/
theorem execute_power (Q : AltProtocol) (N : ℕ → ℕ) (κ : ℕ) :
    (Q.power N).toKeyExchange.execute κ =
      (Cslib.Probability.PMF.iid (Q.toKeyExchange.execute κ) (N κ)).map fun os =>
        ⟨(List.ofFn os).flatMap
            (fun o => o.transcript ++ List.replicate (Q.rounds κ % 2) false),
         (List.ofFn os).flatMap (fun o => o.aliceKey),
         (List.ofFn os).flatMap (fun o => o.bobKey)⟩ := by
  classical
  let n := N κ
  let cA := Q.coinsA κ
  let cB := Q.coinsB κ
  let μA := Cslib.BitString.uniformList cA
  let μB := Cslib.BitString.uniformList cB
  let pairLaw := μA.bind fun a => μB.map fun b => (a, b)
  let rowsAgg := Cslib.Crypto.AltProtocol.execute_power_rows Q κ n
  let agg := Cslib.Crypto.AltProtocol.execute_power_aggregate Q κ n
  let one := Cslib.Crypto.AltProtocol.execute_power_one Q κ
  have hleft : (Q.power N).toKeyExchange.execute κ =
      ((Cslib.BitString.uniformList (n * cA)).map (Cslib.BitString.listRows n cA)).bind
        (fun as => ((Cslib.BitString.uniformList (n * cB)).map
          (Cslib.BitString.listRows n cB)).map (fun bs => rowsAgg as bs)) := by
    simp only [Cslib.Crypto.AltProtocol.toKeyExchange]
    simp_rw [power_run_eq_rows]
    change (Cslib.BitString.uniformList (n * cA)).bind (fun rA =>
      (Cslib.BitString.uniformList (n * cB)).map (fun rB =>
        rowsAgg (Cslib.BitString.listRows n cA rA)
          (Cslib.BitString.listRows n cB rB))) = _
    rw [bind_map_factor]
  have hrowA :
      (Cslib.BitString.uniformList (n * cA)).map (Cslib.BitString.listRows n cA) =
        (Cslib.Probability.PMF.iid μA n).map List.ofFn := by
    simpa [cA, μA, PMF.map_id] using Cslib.BitString.uniformList_map_listRows n cA id
  have hrowB :
      (Cslib.BitString.uniformList (n * cB)).map (Cslib.BitString.listRows n cB) =
        (Cslib.Probability.PMF.iid μB n).map List.ofFn := by
    simpa [cB, μB, PMF.map_id] using Cslib.BitString.uniformList_map_listRows n cB id
  have hpair :
      ((Cslib.BitString.uniformList (n * cA)).map (Cslib.BitString.listRows n cA)).bind
          (fun as => ((Cslib.BitString.uniformList (n * cB)).map
            (Cslib.BitString.listRows n cB)).map (fun bs => rowsAgg as bs)) =
        (Cslib.Probability.PMF.iid pairLaw n).map fun p =>
          rowsAgg (List.ofFn fun i => (p i).1) (List.ofFn fun i => (p i).2) := by
    rw [hrowA, hrowB]
    exact iid_pairLists_eq_pairwise_bind μA μB n rowsAgg
  have hone : Q.toKeyExchange.execute κ = pairLaw.map one := by
    dsimp [pairLaw, μA, μB, one]
    have hExec : Q.toKeyExchange.execute κ =
        ((Cslib.BitString.uniformList (Q.coinsA κ)).bind fun a =>
          (Cslib.BitString.uniformList (Q.coinsB κ)).map
            (execute_power_one Q κ ∘ fun b => (a, b))) := rfl
    rw [hExec]
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hleftpair : (Q.power N).toKeyExchange.execute κ =
      (Cslib.Probability.PMF.iid pairLaw n).map (fun p =>
        rowsAgg (List.ofFn fun i => (p i).1) (List.ofFn fun i => (p i).2)) := by
    rw [hleft]
    exact hpair
  have haggs : (fun p : Fin n → List Bool × List Bool =>
      rowsAgg (List.ofFn fun i => (p i).1) (List.ofFn fun i => (p i).2)) =
      (fun p => agg (fun i => one (p i))) := by
    funext p
    simpa [rowsAgg, agg, one] using execute_power_rows_eq_aggregate Q κ n p
  have hright :
      (Cslib.Probability.PMF.iid (Q.toKeyExchange.execute κ) n).map agg =
        (Cslib.Probability.PMF.iid pairLaw n).map (fun p => agg (fun i => one (p i))) := by
    rw [hone, Cslib.Probability.PMF.iid_map, PMF.map_comp]
    rfl
  calc
    (Q.power N).toKeyExchange.execute κ =
        (Cslib.Probability.PMF.iid pairLaw n).map (fun p =>
          rowsAgg (List.ofFn fun i => (p i).1) (List.ofFn fun i => (p i).2)) := hleftpair
    _ = (Cslib.Probability.PMF.iid pairLaw n).map (fun p => agg (fun i => one (p i))) := by
      rw [haggs]
    _ = (Cslib.Probability.PMF.iid (Q.toKeyExchange.execute κ) n).map agg := hright.symm

end Cslib.Crypto.AltProtocol

namespace Cslib.Crypto

/-- The transcript of `glSend` on coins `R`: every bit of `R` followed by Bob's dummy `false`. -/
def glInterleave (R : List Bool) : List Bool := R.flatMap fun b => [b, false]

namespace AltProtocol

/-- Alice sends her `L κ` coins `R` one per round, Bob answering `false`; Alice outputs the inner
product of `R` with her private input, Bob that of the bits Alice sent with his. -/
def glSend (L : ℕ → ℕ) : AltProtocol where
  rounds κ := 2 * L κ
  coinsA κ := L κ
  coinsB _ := 0
  msgA _ _ r t := r.getD (t.length / 2) false
  msgB _ _ _ _ := false
  outA _ x r _ := [Cslib.BitString.listDot r x]
  outB _ y _ t := [Cslib.BitString.listDot (Cslib.Kolmogorov.evenBits t) y]

/-- `Q` followed by one Goldreich–Levin bit: the new keys are `⟨R, key⟩` for a uniform `R` of
length `L κ` sent by Alice. -/
def glBit (Q : AltProtocol) (L : ℕ → ℕ) : AltProtocol := Q.seq (glSend L)

private theorem transcript_glSend_interleave_getElem (R : List Bool) (i : ℕ)
    (hi : i < R.length) :
    (glInterleave R)[2 * i]'(by simp [glInterleave, List.length_flatMap]; omega) = R[i] ∧
      (glInterleave R)[2 * i + 1]'(by simp [glInterleave, List.length_flatMap]; omega) = false := by
  induction R generalizing i with
  | nil => simp at hi
  | cons b R ih =>
    cases i with
    | zero => simp [glInterleave]
    | succ i =>
      have hi' : i < R.length := by simpa using hi
      have h := ih i hi'
      constructor
      · simpa [glInterleave, Nat.mul_succ] using h.1
      · simpa [glInterleave, Nat.mul_succ] using h.2

/-- On coins `R` of length `L κ`, the transcript of `glSend L` is `glInterleave R`. -/
theorem transcript_glSend (L : ℕ → ℕ) (κ : ℕ) (x y R r' : List Bool) (hR : R.length = L κ) :
    (glSend L).transcript κ x y R r' = glInterleave R := by
  apply transcript_eq_of_spec
  · simp [glInterleave, glSend, List.length_flatMap, hR]
    omega
  · intro p hp
    have hlen : (glInterleave R).length = 2 * R.length := by
      simp [glInterleave, List.length_flatMap]
      omega
    have hp' : p < 2 * R.length := by simpa [hlen] using hp
    have hpR : p / 2 < R.length := by omega
    have htake : ((glInterleave R).take p).length = p := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)]
    by_cases heven : p % 2 = 0
    · have hpos : 2 * (p / 2) = p := by
        have hdiv := Nat.mod_add_div p 2
        rw [heven, Nat.zero_add] at hdiv
        exact hdiv
      have hflat := transcript_glSend_interleave_getElem R (p / 2) hpR
      have hvalue : (glInterleave R)[p] = R[p / 2] := by
        simpa only [hpos] using hflat.1
      have hget : R.getD (p / 2) false = R[p / 2] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpR]
      rw [ite_eq_left heven]
      simp only [glSend]
      rw [htake]
      exact hvalue.trans hget.symm
    · have hpos : 2 * (p / 2) + 1 = p := by
        have hmod : p % 2 = 1 := by omega
        have hdiv := Nat.mod_add_div p 2
        rw [hmod] at hdiv
        omega
      have hflat := transcript_glSend_interleave_getElem R (p / 2) hpR
      have hvalue : (glInterleave R)[p] = false := by
        simpa only [hpos] using hflat.2
      rw [ite_eq_right heven]
      simp only [glSend]
      exact hvalue

/-- The even-position bits of `glInterleave R` are `R`. -/
theorem evenBits_glInterleave (R : List Bool) :
    Cslib.Kolmogorov.evenBits (glInterleave R) = R := by
  induction R with
  | nil => rfl
  | cons b R ih => simpa [glInterleave, Cslib.Kolmogorov.evenBits] using ih

/-- The keys of `Q.glBit L` are single bits. -/
theorem oneBit_glBit (Q : AltProtocol) (L : ℕ → ℕ) : (Q.glBit L).OneBit := by
  intro κ rA rB _ _
  simp [run, glBit, seq, glSend]

private theorem isPoly_glSend_evenBits_indexed (t : List Bool) :
    Cslib.Kolmogorov.evenBits t =
      (List.range ((t.length + 1) / 2)).map (fun i => t.getD (2 * i) false) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i < (t.length + 1) / 2 := by
      simpa [Cslib.Kolmogorov.length_evenBits] using hi₁
    rw [List.getElem_map, List.getElem_range]
    have hidx : 2 * i < t.length := by omega
    calc
      (Cslib.Kolmogorov.evenBits t)[i] = t[2 * i] :=
        Cslib.Kolmogorov.getElem_evenBits t i hidx
      _ = t.getD (2 * i) false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        rfl

/-- `glSend L` is polynomial-time when `L` is. -/
theorem isPoly_glSend {L : ℕ → ℕ}
    (hL : Turing.MultiTapeTM.ComputableInPolyTime L
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    (glSend L).IsPoly := by
  unfold IsPoly
  refine ⟨ComputableInPolyTime.unary_mul' (.const 2) hL, hL,
    ComputableInPolyTime.const 0, ?_, ?_, ?_, ?_⟩
  · change ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        p.2.2.1.getD (p.2.2.2.length / 2) false) encPartyIn encBool
    polytime
  · exact ComputableInPolyTime.const false
  · change ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        [Cslib.BitString.listDot p.2.2.1 p.2.1]) encPartyIn encBits
    polytime
  · change ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        [Cslib.BitString.listDot (Cslib.Kolmogorov.evenBits p.2.2.2) p.2.1])
      encPartyIn encBits
    simp only [isPoly_glSend_evenBits_indexed]
    polytime

/-- `Q.glBit L` is polynomial-time when `Q` and `L` are. -/
theorem isPoly_glBit {Q : AltProtocol} (hQ : Q.IsPoly) {L : ℕ → ℕ}
    (hL : Turing.MultiTapeTM.ComputableInPolyTime L
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    (Q.glBit L).IsPoly := by
  exact isPoly_seq hQ (isPoly_glSend hL)

/-- The execution of `Q.glBit L` is an execution of `Q` followed by a uniform `R`; the keys are
the inner products of `R` with the keys of `Q`. -/
theorem execute_glBit (Q : AltProtocol) (L : ℕ → ℕ) (κ : ℕ) :
    (Q.glBit L).toKeyExchange.execute κ =
      (Q.toKeyExchange.execute κ).bind fun o =>
        (Cslib.BitString.uniformList (L κ)).map fun R =>
          ⟨o.transcript ++ List.replicate (Q.rounds κ % 2) false ++ glInterleave R,
           [Cslib.BitString.listDot R o.aliceKey], [Cslib.BitString.listDot R o.bobKey]⟩ := by
  rw [glBit, execute_seq]
  have hQ : Q.toKeyExchange.execute κ =
      (Cslib.BitString.uniformList (Q.coinsA κ)).bind fun rA =>
        (Cslib.BitString.uniformList (Q.coinsB κ)).bind fun rB =>
          PMF.pure ⟨(Q.run κ [] [] rA rB).1,
            (Q.run κ [] [] rA rB).2.1, (Q.run κ [] [] rA rB).2.2⟩ := rfl
  rw [hQ]
  rw [show (glSend L).coinsA κ = L κ from rfl,
    show (glSend L).coinsB κ = 0 from rfl, Cslib.BitString.uniformList_zero]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map]
  have hRun (x y R : List Bool) (hR : R.length = L κ) :
      (glSend L).run κ x y R [] =
        (glInterleave R, [Cslib.BitString.listDot R x],
          [Cslib.BitString.listDot R y]) := by
    change ((glSend L).transcript κ x y R [],
      [Cslib.BitString.listDot R x],
      [Cslib.BitString.listDot
        (Cslib.Kolmogorov.evenBits ((glSend L).transcript κ x y R [])) y]) = _
    rw [transcript_glSend L κ x y R [] hR, evenBits_glInterleave]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro rA _
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro rB _
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro R hR
  have hlen := Cslib.BitString.length_of_mem_support_uniformList hR
  apply congrArg PMF.pure
  simp only [hRun _ _ _ hlen]

/-- Appending the Goldreich–Levin bit does not increase the disagreement probability. -/
theorem disagreement_glBit_le (Q : AltProtocol) (L : ℕ → ℕ) (κ : ℕ) :
    (Q.glBit L).toKeyExchange.disagreement κ ≤ Q.toKeyExchange.disagreement κ := by
  classical
  rw [KeyExchange.disagreement, execute_glBit, PMF.toOuterMeasure_bind_apply]
  rw [KeyExchange.disagreement]
  calc
    (∑' o, (Q.toKeyExchange.execute κ) o *
      (PMF.map (fun R : List Bool =>
        (⟨o.transcript ++ List.replicate (Q.rounds κ % 2) false ++ glInterleave R,
          [Cslib.BitString.listDot R o.aliceKey],
          [Cslib.BitString.listDot R o.bobKey]⟩ :
            KeyExchange.Outcome (List Bool) (fun _ => List Bool)))
        (Cslib.BitString.uniformList (L κ))).toOuterMeasure
          {o' | o'.aliceKey ≠ o'.bobKey}) ≤
      ∑' o, (Q.toKeyExchange.execute κ) o *
        ({o | o.aliceKey ≠ o.bobKey}.indicator 1 o) := by
          apply tsum_le_tsum
          intro o
          by_cases hk : o.aliceKey = o.bobKey
          · simp [hk]
          · have hinner := Cslib.Probability.PMF.toOuterMeasure_le_one
                (PMF.map (fun R : List Bool =>
                  (⟨o.transcript ++ List.replicate (Q.rounds κ % 2) false ++ glInterleave R,
                    [Cslib.BitString.listDot R o.aliceKey],
                    [Cslib.BitString.listDot R o.bobKey]⟩ :
                      KeyExchange.Outcome (List Bool) (fun _ => List Bool)))
                  (Cslib.BitString.uniformList (L κ)))
                {o' | o'.aliceKey ≠ o'.bobKey}
            calc
              (Q.toKeyExchange.execute κ) o *
                  (PMF.map (fun R : List Bool =>
                    (⟨o.transcript ++ List.replicate (Q.rounds κ % 2) false ++ glInterleave R,
                      [Cslib.BitString.listDot R o.aliceKey],
                      [Cslib.BitString.listDot R o.bobKey]⟩ :
                        KeyExchange.Outcome (List Bool) (fun _ => List Bool)))
                    (Cslib.BitString.uniformList (L κ))).toOuterMeasure
                    {o' | o'.aliceKey ≠ o'.bobKey} ≤
                (Q.toKeyExchange.execute κ) o * 1 := by gcongr
              _ = (Q.toKeyExchange.execute κ) o *
                    ({o | o.aliceKey ≠ o.bobKey}.indicator 1 o) := by
                simp [hk]
    _ = (Q.toKeyExchange.execute κ).toOuterMeasure
        {o | o.aliceKey ≠ o.bobKey} :=
      (Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator _ _).symm

end AltProtocol

/-- `R` with its bit `i` flipped. -/
def flipAt (i : ℕ) (R : List Bool) : List Bool :=
  (List.range R.length).map fun j => Bool.xor (R.getD j false) (decide (j = i))

/-- One vote for coordinate `i`: for a uniform `R` of length `L`, the XOR of two independent
predictions at `R` and at `R` with bit `i` flipped. -/
noncomputable def glVote (pred : List Bool → Cslib.ProbComp Bool) (L i : ℕ) :
    Cslib.ProbComp Bool := do
  let R ← Cslib.BitString.sampleList L
  let b₁ ← pred R
  let b₂ ← pred (flipAt i R)
  pure (Bool.xor b₁ b₂)

/-- The majority of `2m` independent votes for coordinate `i`: `true` iff more than `m` votes
are `true`. -/
noncomputable def glMajority (pred : List Bool → Cslib.ProbComp Bool) (L m i : ℕ) :
    Cslib.ProbComp Bool :=
  (fun c => decide (m < c)) <$> Cslib.OracleComp.countTrue (2 * m) (glVote pred L i)

/-- The unique Goldreich–Levin decoder: the majority bits of the coordinates `0, …, L - 1`. -/
noncomputable def glDecode (pred : List Bool → Cslib.ProbComp Bool) (L m : ℕ) :
    Cslib.ProbComp (List Bool) :=
  (List.range L).mapM (glMajority pred L m)

/-- If the predictor is probabilistic polynomial-time and `L`, `m` are polynomial-time, the
decoder is probabilistic polynomial-time. -/
theorem isPPTOn_glDecode {α : Type} {input : α ↪ List Bool}
    {pred : α → List Bool → Cslib.ProbComp Bool} {L m : α → ℕ}
    (hpred : Cslib.Probability.IsPPTOn
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool (fun p => pred p.1 p.2))
    (hL : Turing.MultiTapeTM.ComputableInPolyTime L input Turing.MultiTapeTM.encUnary)
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m input Turing.MultiTapeTM.encUnary) :
    Cslib.Probability.IsPPTOn input Turing.MultiTapeTM.encBits
      (fun a => glDecode (pred a) (L a) (m a)) := by
  have hfst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => p.1) (encProd input encUnary) input :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst input encUnary
  have hL' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => L p.1) (encProd input encUnary) encUnary := hL.comp hfst
  have hm' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => m p.1) (encProd input encUnary) encUnary := hm.comp hfst
  have hflip : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ => flipAt p.2 p.1)
      (encProd encBits encUnary) encBits := by
    polytime [flipAt]
  have hfirstPrep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × ℕ) × List Bool => (q.1.1, q.2))
      (encProd (encProd input encUnary) encBits) (encProd input encBits) := by
    fun_prop
  have hfirst : Cslib.Probability.IsPPTOn (encProd (encProd input encUnary) encBits)
      Turing.MultiTapeTM.encBool
      (fun q : (α × ℕ) × List Bool => pred q.1.1 q.2) :=
    hpred.preprocess hfirstPrep
  have hsecondPrep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((α × ℕ) × List Bool) × Bool =>
        (q.1.1.1, flipAt q.1.1.2 q.1.2))
      (encProd (encProd (encProd input encUnary) encBits) Turing.MultiTapeTM.encBool)
      (encProd input encBits) := by
    have hri : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : ((α × ℕ) × List Bool) × Bool => (q.1.2, q.1.1.2))
        (encProd (encProd (encProd input encUnary) encBits) Turing.MultiTapeTM.encBool)
        (encProd encBits encUnary) := by
      fun_prop
    have ha : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : ((α × ℕ) × List Bool) × Bool => q.1.1.1)
        (encProd (encProd (encProd input encUnary) encBits) Turing.MultiTapeTM.encBool)
        input := by
      fun_prop
    exact ha.prod (hflip.comp hri)
  have hsecond : Cslib.Probability.IsPPTOn
      (encProd (encProd (encProd input encUnary) encBits) Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encBool
      (fun q : ((α × ℕ) × List Bool) × Bool =>
        pred q.1.1.1 (flipAt q.1.1.2 q.1.2)) :=
    hpred.preprocess hsecondPrep
  have hxor : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × ℕ) × List Bool) × Bool) × Bool => Bool.xor q.1.2 q.2)
      (encProd (encProd (encProd (encProd input encUnary) encBits) Turing.MultiTapeTM.encBool)
        Turing.MultiTapeTM.encBool) Turing.MultiTapeTM.encBool := by
    fun_prop
  have hsecondXor : Cslib.Probability.IsPPTOn
      (encProd (encProd (encProd input encUnary) encBits) Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encBool
      (fun q : ((α × ℕ) × List Bool) × Bool =>
        (fun b₂ => Bool.xor q.2 b₂) <$>
          pred q.1.1.1 (flipAt q.1.1.2 q.1.2)) :=
    hsecond.map_with hxor
  have hcontinuation : Cslib.Probability.IsPPTOn
      (encProd (encProd input encUnary) encBits) Turing.MultiTapeTM.encBool
      (fun q : (α × ℕ) × List Bool => do
        let b₁ ← pred q.1.1 q.2
        (fun b₂ => Bool.xor b₁ b₂) <$> pred q.1.1 (flipAt q.1.2 q.2)) :=
    hfirst.bind_with hsecondXor
  have hsample : Cslib.Probability.IsPPTOn (encProd input encUnary)
      Turing.MultiTapeTM.encBits (fun p : α × ℕ => Cslib.BitString.sampleList (L p.1)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.sampleList hL'
  have hvote : Cslib.Probability.IsPPTOn (encProd input encUnary)
      Turing.MultiTapeTM.encBool
      (fun p : α × ℕ => glVote (pred p.1) (L p.1) p.2) := by
    apply (hsample.bind_with
      (second := fun p R => do
        let b₁ ← pred p.1 R
        (fun b₂ => Bool.xor b₁ b₂) <$> pred p.1 (flipAt p.2 R)) hcontinuation).congr
    intro p
    simp [Cslib.Crypto.glVote, map_eq_bind_pure_comp]
  have hcount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => 2 * m p.1) (encProd input encUnary) encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hm'
  have hvoteCount := hvote.countTrue hcount
  have hmThreshold : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => m q.1.1)
      (encProd (encProd input encUnary) encUnary) encUnary :=
    hm'.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst (encProd input encUnary) encUnary)
  have hthreshold : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => decide (m q.1.1 < q.2))
      (encProd (encProd input encUnary) encUnary) Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hmThreshold
      (Turing.MultiTapeTM.ComputableInPolyTime.snd (encProd input encUnary) encUnary)
  have hmajority : Cslib.Probability.IsPPTOn (encProd input encUnary)
      Turing.MultiTapeTM.encBool
      (fun p : α × ℕ => glMajority (pred p.1) (L p.1) (m p.1) p.2) := by
    apply (hvoteCount.map_with
      (f := fun p c => decide (m p.1 < c)) hthreshold).congr
    intro p
    rfl
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : α => List.range (L a)) input (encList encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.range.comp hL
  have hmapM : Cslib.Probability.IsPPTOn input (encList Turing.MultiTapeTM.encBool)
      (fun a => (List.range (L a)).mapM
        (fun i => glMajority (pred a) (L a) (m a) i)) :=
    Cslib.Probability.IsPPTOn.mapMWith
      (program := fun (a : α) (i : ℕ) => glMajority (pred a) (L a) (m a) i)
      hmajority hrange
  have hbits := hmapM.map Turing.MultiTapeTM.ComputableInPolyTime.listToBits
  apply hbits.congr
  intro a
  rw [show (fun l : List Bool => l) = id from rfl, id_map]
  rfl

/-- Flipping coordinate `i` changes the inner product by `x[i]` when `R` has length `x.length`. -/
private theorem glDecode_vote_inner_xor (x : List Bool) (i : Fin x.length)
    (R : List Bool) (hR : R.length = x.length) :
    Bool.xor (Cslib.BitString.listDot R x)
      (Cslib.BitString.listDot (Cslib.Crypto.flipAt i.val R) x) = x.getD i.val false := by
  let e := (List.range R.length).map fun j => decide (j = i.val)
  have hflip : Cslib.Crypto.flipAt i.val R = R.zipWith Bool.xor e := by
    apply List.ext_getElem
    · simp [Cslib.Crypto.flipAt, e]
    · intro j hj₁ _
      have hj : j < R.length := by
        simpa only [Cslib.Crypto.flipAt, List.length_map, List.length_range] using hj₁
      simp only [Cslib.Crypto.flipAt, e, List.getElem_map, List.getElem_range,
        List.getElem_zipWith]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
  have he : Cslib.BitString.listDot e x = x.getD i.val false := by
    rw [Cslib.BitString.listDot_eq_sum_getD]
    have hiR : i.val < R.length := by simp [hR]
    let iE : Fin e.length := ⟨i.val, by simpa [e] using hiR⟩
    calc
      (∑ j : Fin e.length, e.getD j.val false * x.getD j.val false) =
          ∑ j : Fin e.length, decide (j.val = i.val) * x.getD j.val false := by
        apply Finset.sum_congr rfl
        intro j _
        rw [List.getD_map_range _ _ (by simpa [e] using j.isLt)]
      _ = x.getD i.val false := by
        rw [Finset.sum_eq_single iE]
        · simp [iE, Bool.mul_eq_and]
        · intro j _ hji
          have hjne : j.val ≠ i.val := by
            intro h
            exact hji (Fin.ext (by simpa [iE] using h))
          simp [hjne, Bool.zero_eq_false, Bool.mul_eq_and]
        · simp
  have hdot := Cslib.BitString.listDot_zipWith_xor (v := R) (w := e) (by simp [e]) x
  rw [hflip, hdot, he]
  cases Cslib.BitString.listDot R x <;> cases x.getD i.val false <;> decide

/-- Flipping a fixed coordinate preserves the uniform distribution on bit strings of that length. -/
private theorem uniformList_flipAt (x : List Bool) (i : Fin x.length) :
    (Cslib.BitString.uniformList x.length).map (Cslib.Crypto.flipAt i.val) =
      Cslib.BitString.uniformList x.length := by
  have hinv : Function.Involutive (Cslib.Crypto.flipAt i.val) := by
    intro R
    apply List.ext_getElem
    · simp [Cslib.Crypto.flipAt]
    · intro j hj₁ _
      have hj : j < R.length := by simpa [Cslib.Crypto.flipAt] using hj₁
      simp only [Cslib.Crypto.flipAt, List.getElem_map, List.getElem_range]
      have hRget : R.getD j false = R[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rfl
      rw [List.getD_map_range _ _ hj, hRget]
      cases R[j] <;> cases (decide (j = i.val)) <;> decide
  refine Cslib.BitString.uniformList_map_of_bijective (Cslib.Crypto.flipAt i.val)
    hinv.bijective ?_ x.length
  intro R
  simp [Cslib.Crypto.flipAt]

/-- A vote has error at most `1/4` when the predictor error is at most `1/8`. -/
private theorem glVote_error_le_quarter_of_predictor
    (pred : List Bool → Cslib.ProbComp Bool) (x : List Bool)
    (hpred : (((Cslib.BitString.uniformList x.length).bind fun R =>
        (Cslib.ProbComp.eval (pred R)).map fun b => b != Cslib.BitString.listDot R x)
          true).toReal ≤ 1 / 8)
    (halgebra : ∀ (i : Fin x.length) (R : List Bool), R.length = x.length →
      Bool.xor (Cslib.BitString.listDot R x)
        (Cslib.BitString.listDot (Cslib.Crypto.flipAt i.val R) x) = x.getD i.val false)
    (huniform : ∀ i : Fin x.length,
      (Cslib.BitString.uniformList x.length).map (Cslib.Crypto.flipAt i.val) =
        Cslib.BitString.uniformList x.length) :
    ∀ i : Fin x.length,
      ((Cslib.ProbComp.eval (Cslib.Crypto.glVote pred x.length i.val)).toOuterMeasure
        {b | b ≠ x.getD i.val false}).toReal ≤ 1 / 4 := by
  classical
  intro i
  let ρ := Cslib.BitString.uniformList x.length
  let μ : PMF ((List Bool × Bool) × Bool) :=
    ρ.bind fun R => (Cslib.ProbComp.eval (pred R)).bind fun b₁ =>
      (Cslib.ProbComp.eval (pred (Cslib.Crypto.flipAt i.val R))).map
        fun b₂ => ((R, b₁), b₂)
  let voteMap : ((List Bool × Bool) × Bool) → Bool := fun q => Bool.xor q.1.2 q.2
  let bad₁ : ((List Bool × Bool) × Bool) → Bool := fun q =>
    q.1.2 != Cslib.BitString.listDot q.1.1 x
  let bad₂ : ((List Bool × Bool) × Bool) → Bool := fun q =>
    q.2 != Cslib.BitString.listDot (Cslib.Crypto.flipAt i.val q.1.1) x
  have hvote : Cslib.ProbComp.eval (Cslib.Crypto.glVote pred x.length i.val) =
      μ.map voteMap := by
    simp [Cslib.Crypto.glVote, μ, ρ, voteMap, Cslib.ProbComp.eval_bind,
      Cslib.BitString.eval_sampleList, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hbad₁ : μ.map bad₁ = ρ.bind fun R =>
      (Cslib.ProbComp.eval (pred R)).map
        (fun b => b != Cslib.BitString.listDot R x) := by
    change (ρ.bind fun R => (Cslib.ProbComp.eval (pred R)).bind fun b₁ =>
      (Cslib.ProbComp.eval (pred (Cslib.Crypto.flipAt i.val R))).map
        fun b₂ => ((R, b₁), b₂)).map bad₁ = _
    rw [PMF.map_bind]
    apply congrArg (fun k : List Bool → PMF Bool => ρ.bind k)
    funext R
    calc
      ((Cslib.ProbComp.eval (pred R)).bind fun b₁ =>
          (Cslib.ProbComp.eval (pred (Cslib.Crypto.flipAt i.val R))).map
            fun b₂ => ((R, b₁), b₂)).map bad₁ =
        (Cslib.ProbComp.eval (pred R)).bind fun b₁ =>
          (Cslib.ProbComp.eval (pred (Cslib.Crypto.flipAt i.val R))).map
            fun b₂ => bad₁ ((R, b₁), b₂) := by
              rw [PMF.map_bind]
              simp only [PMF.map_comp, Function.comp_def]
      _ = (Cslib.ProbComp.eval (pred R)).bind fun b₁ =>
          PMF.pure (b₁ != Cslib.BitString.listDot R x) := by
        congr 1
        funext b₁
        change (Cslib.ProbComp.eval (pred (Cslib.Crypto.flipAt i.val R))).map
            (Function.const Bool (b₁ != Cslib.BitString.listDot R x)) = _
        exact PMF.map_const _ _
      _ = (Cslib.ProbComp.eval (pred R)).map
          (fun b => b != Cslib.BitString.listDot R x) := by
        exact PMF.bind_pure_comp _ _
  have hbad₂ : μ.map bad₂ = ρ.bind fun R =>
      (Cslib.ProbComp.eval (pred (Cslib.Crypto.flipAt i.val R))).map
        (fun b => b != Cslib.BitString.listDot (Cslib.Crypto.flipAt i.val R) x) := by
    simp [μ, ρ, bad₂, PMF.map_bind, PMF.bind_const,
      PMF.map_comp, Function.comp_def]
  have hflip : (ρ.bind fun R =>
      (Cslib.ProbComp.eval (pred (Cslib.Crypto.flipAt i.val R))).map
        (fun b => b != Cslib.BitString.listDot (Cslib.Crypto.flipAt i.val R) x)) =
      ρ.bind fun R => (Cslib.ProbComp.eval (pred R)).map
        (fun b => b != Cslib.BitString.listDot R x) := by
    calc
      _ = (ρ.map (Cslib.Crypto.flipAt i.val)).bind fun R =>
          (Cslib.ProbComp.eval (pred R)).map
            (fun b => b != Cslib.BitString.listDot R x) := by
        exact (PMF.bind_map ρ (Cslib.Crypto.flipAt i.val) fun R =>
          (Cslib.ProbComp.eval (pred R)).map
            (fun b => b != Cslib.BitString.listDot R x)).symm
      _ = _ := by rw [huniform i]
  have hbad₁set : {q | bad₁ q = true} =
      bad₁ ⁻¹' ({true} : Set Bool) := rfl
  have hbad₂set : {q | bad₂ q = true} =
      bad₂ ⁻¹' ({true} : Set Bool) := rfl
  have hbad₁prob : (μ.toOuterMeasure {q | bad₁ q = true}).toReal ≤ 1 / 8 := by
    rw [hbad₁set, ← PMF.toOuterMeasure_map_apply, hbad₁]
    simpa [ρ, PMF.toOuterMeasure_apply_singleton] using hpred
  have hbad₂prob : (μ.toOuterMeasure {q | bad₂ q = true}).toReal ≤ 1 / 8 := by
    rw [hbad₂set, ← PMF.toOuterMeasure_map_apply, hbad₂, hflip]
    simpa [ρ, PMF.toOuterMeasure_apply_singleton] using hpred
  have hcover :
      {q | voteMap q ≠ x.getD i.val false} ∩ μ.support ⊆
        {q | bad₁ q = true} ∪ {q | bad₂ q = true} := by
    rintro q ⟨hq, hqmem⟩
    have hR : q.1.1 ∈ ρ.support := by
      simp only [μ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hqmem
      rcases hqmem with ⟨R, hR, b₁, hb₁, b₂, hb₂, hqeq⟩
      cases hqeq
      exact hR
    have hlen : q.1.1.length = x.length :=
      Cslib.BitString.length_of_mem_support_uniformList hR
    have halg := halgebra i q.1.1 hlen
    by_cases h₁ : q.1.2 = Cslib.BitString.listDot q.1.1 x
    · by_cases h₂ : q.2 =
          Cslib.BitString.listDot (Cslib.Crypto.flipAt i.val q.1.1) x
      · exfalso
        apply hq
        simpa [voteMap, h₁, h₂] using halg
      · right
        simp [bad₂, h₂]
    · left
      simp [bad₁, h₁]
  have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_le_add μ hcover
  have hmass :
      (Cslib.ProbComp.eval (Cslib.Crypto.glVote pred x.length i.val)).toOuterMeasure
          {b | b ≠ x.getD i.val false} =
        μ.toOuterMeasure {q | voteMap q ≠ x.getD i.val false} := by
    rw [hvote, PMF.toOuterMeasure_map_apply]
    rfl
  calc
    ((Cslib.ProbComp.eval (Cslib.Crypto.glVote pred x.length i.val)).toOuterMeasure
        {b | b ≠ x.getD i.val false}).toReal =
      (μ.toOuterMeasure {q | voteMap q ≠ x.getD i.val false}).toReal := by rw [hmass]
    _ = (μ.toOuterMeasure
        ({q | voteMap q ≠ x.getD i.val false} ∩ μ.support)).toReal := by
      rw [← PMF.toOuterMeasure_apply_inter_support]
    _ ≤ (μ.toOuterMeasure {q | bad₁ q = true}).toReal +
          (μ.toOuterMeasure {q | bad₂ q = true}).toReal := hunion
    _ ≤ 1 / 8 + 1 / 8 := add_le_add hbad₁prob hbad₂prob
    _ = 1 / 4 := by norm_num

/-- Independent votes with error at most `1/4` give majority error at most `(3/4)^m`. -/
private theorem glMajority_error_le_pow_of_vote_error
    (pred : List Bool → Cslib.ProbComp Bool) (x : List Bool) (m : ℕ)
    (i : Fin x.length)
    (hvote : ((Cslib.ProbComp.eval (Cslib.Crypto.glVote pred x.length i.val)).toOuterMeasure
      {b | b ≠ x.getD i.val false}).toReal ≤ 1 / 4) :
    ((Cslib.ProbComp.eval (Cslib.Crypto.glMajority pred x.length m i.val)).toOuterMeasure
      {b | b ≠ x.getD i.val false}).toReal ≤ (3 / 4 : ℝ) ^ m := by
  classical
  let μ := Cslib.ProbComp.eval (Cslib.Crypto.glVote pred x.length i.val)
  let z := x.getD i.val false
  let bad : Bool → Bool := fun b => decide (b ≠ z)
  have hbad : bad ⁻¹' ({true} : Set Bool) = {b | b ≠ z} := by
    ext b
    simp [bad]
  have hq : ((μ.map bad) true).toReal ≤ 1 / 4 := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rw [hbad]
    simpa [μ, z] using hvote
  let voteCount : (Fin (2 * m) → Bool) → ℕ := fun v => ∑ j, (v j).toNat
  let majority : (Fin (2 * m) → Bool) → Bool := fun v => decide (m < voteCount v)
  let errors : (Fin (2 * m) → Bool) → Fin (2 * m) → Bool := fun v j => bad (v j)
  let tail : Set (Fin (2 * m) → Bool) :=
    {v | m ≤ (Finset.univ.filter fun j => v j = true).card}
  have hlaw : Cslib.ProbComp.eval (Cslib.Crypto.glMajority pred x.length m i.val) =
      (Cslib.Probability.PMF.iid μ (2 * m)).map majority := by
    simp only [Cslib.Crypto.glMajority, Cslib.ProbComp.eval_map,
      Cslib.ProbComp.eval_countTrue]
    rw [← Cslib.Probability.PMF.iid_eq_pi μ (2 * m), PMF.map_comp]
    rfl
  have hsub : {v | majority v ≠ z} ⊆ errors ⁻¹' tail := by
    intro v hv
    change majority v ≠ z at hv
    change m ≤ (Finset.univ.filter fun j : Fin (2 * m) => errors v j = true).card
    have hcard : (Finset.univ.filter fun j : Fin (2 * m) => v j = true).card =
        voteCount v := by
      rw [Finset.card_filter]
      unfold voteCount
      apply Finset.sum_congr rfl
      intro j hj
      cases v j <;> rfl
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m)))) (fun j => v j = true)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hsets : (Finset.univ.filter fun j : Fin (2 * m) => v j ≠ true) =
        (Finset.univ.filter fun j : Fin (2 * m) => v j = false) := by
      ext j
      cases v j <;> simp
    have hfalsepart : (Finset.univ.filter fun j : Fin (2 * m) => v j = false).card +
        (Finset.univ.filter fun j : Fin (2 * m) => v j = true).card = 2 * m := by
      calc
        _ = (Finset.univ.filter fun j : Fin (2 * m) => v j ≠ true).card +
            (Finset.univ.filter fun j : Fin (2 * m) => v j = true).card := by rw [← hsets]
        _ = 2 * m := by simpa [Nat.add_comm] using hpart
    cases hz : z with
    | false =>
        have hmajority : majority v = true := by
          cases h : majority v <;> simp [hz, h] at hv ⊢
        have hcount : m < voteCount v := by simpa [majority] using hmajority
        have hwrong : (Finset.univ.filter fun j : Fin (2 * m) => v j = true).card =
            (Finset.univ.filter fun j : Fin (2 * m) => errors v j = true).card := by
          simp [errors, bad, hz]
        rw [← hwrong, hcard]
        exact Nat.le_of_lt hcount
    | true =>
        have hmajority : majority v = false := by
          cases h : majority v <;> simp [hz, h] at hv ⊢
        have hcount : voteCount v ≤ m := by
          have hnot : ¬ m < voteCount v := by
            intro hlt
            have : majority v = true := by simp [majority, hlt]
            rw [this] at hmajority
            contradiction
          omega
        have hwrong : (Finset.univ.filter fun j : Fin (2 * m) => v j = false).card =
            (Finset.univ.filter fun j : Fin (2 * m) => errors v j = true).card := by
          simp [errors, bad, hz]
        rw [← hwrong]
        omega
  have hmap : Cslib.Probability.PMF.iid (μ.map bad) (2 * m) =
      (Cslib.Probability.PMF.iid μ (2 * m)).map errors := by
    exact Cslib.Probability.PMF.iid_map μ bad (2 * m)
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  calc
    ((Cslib.Probability.PMF.iid μ (2 * m)).toOuterMeasure {v | majority v ≠ z}).toReal ≤
        ((Cslib.Probability.PMF.iid μ (2 * m)).toOuterMeasure (errors ⁻¹' tail)).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub
    _ = ((Cslib.Probability.PMF.iid (μ.map bad) (2 * m)).toOuterMeasure tail).toReal := by
      rw [← PMF.toOuterMeasure_map_apply, ← hmap]
    _ ≤ (3 / 4 : ℝ) ^ m := by
      have htail := Cslib.Probability.PMF.iid_card_ge_le hq (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) m
      norm_num at htail
      simpa [tail] using htail

/-- Coordinate-wise majority error bounds give a decoder error bound by a union bound. -/
private theorem glDecode_error_le_card_mul_of_majority_error
    (pred : List Bool → Cslib.ProbComp Bool) (x : List Bool) (m : ℕ)
    (hmajority : ∀ i : Fin x.length,
      ((Cslib.ProbComp.eval (Cslib.Crypto.glMajority pred x.length m i.val)).toOuterMeasure
        {b | b ≠ x.getD i.val false}).toReal ≤ (3 / 4 : ℝ) ^ m) :
    ((Cslib.ProbComp.eval (Cslib.Crypto.glDecode pred x.length m)).toOuterMeasure
      {y | y ≠ x}).toReal ≤ x.length * (3 / 4 : ℝ) ^ m := by
  have heval : Cslib.ProbComp.eval (Cslib.Crypto.glDecode pred x.length m) =
      (Cslib.Probability.PMF.piFin fun i : Fin x.length =>
        Cslib.ProbComp.eval (Cslib.Crypto.glMajority pred x.length m i.val)).map List.ofFn := by
    simpa [Cslib.Crypto.glDecode] using
      (Cslib.ProbComp.eval_mapM_range x.length
        (fun n => Cslib.Crypto.glMajority pred x.length m n))
  have hcover : ∀ v : Fin x.length → Bool, List.ofFn v ≠ x →
      ∃ i : Fin x.length, v i ≠ x.getD i.val false := by
    intro v hv
    by_contra hnone
    have hcoord : ∀ i : Fin x.length, v i = x.getD i.val false := by
      intro i
      by_contra hne
      exact hnone ⟨i, hne⟩
    apply hv
    calc
      List.ofFn v = List.ofFn (fun i : Fin x.length => x.getD i.val false) :=
        congrArg List.ofFn (funext hcoord)
      _ = x := List.ofFn_getD_eq_of_length false (n := x.length) (l := x) rfl
  have hunion :
      ((Cslib.Probability.PMF.piFin fun i : Fin x.length =>
        Cslib.ProbComp.eval (Cslib.Crypto.glMajority pred x.length m i.val)).toOuterMeasure
        {v | List.ofFn v ≠ x}).toReal ≤
        x.length * (3 / 4 : ℝ) ^ m := by
    simpa using
      (Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul
        (Cslib.Probability.PMF.piFin fun i : Fin x.length =>
          Cslib.ProbComp.eval (Cslib.Crypto.glMajority pred x.length m i.val))
        Finset.univ
        (fun i : Fin x.length => {v | v i ≠ x.getD i.val false})
        (E := {v | List.ofFn v ≠ x})
        (by
          intro v hv
          obtain ⟨i, hi⟩ := hcover v hv
          exact ⟨i, Finset.mem_univ i, hi⟩)
        (by
          intro i hi
          change ((Cslib.Probability.PMF.piFin fun j : Fin x.length =>
            Cslib.ProbComp.eval (Cslib.Crypto.glMajority pred x.length m j.val)).toOuterMeasure
            ((fun v : Fin x.length → Bool => v i) ⁻¹'
              {b | b ≠ x.getD i.val false})).toReal ≤ (3 / 4 : ℝ) ^ m
          rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.piFin_map_eval]
          exact hmajority i))
  rw [heval, PMF.toOuterMeasure_map_apply]
  simpa using hunion

/-- If on a uniform `R` the predictor differs from `⟨R, x⟩` with probability at most `1/8`, then
the decoder with `2m` votes per coordinate outputs `x` with probability at least
`1 - |x| · (3/4)^m`. -/
theorem glDecode_correct (pred : List Bool → Cslib.ProbComp Bool)
    (x : List Bool) (m : ℕ)
    (hpred : (((Cslib.BitString.uniformList x.length).bind fun R =>
        (Cslib.ProbComp.eval (pred R)).map fun b => b != Cslib.BitString.listDot R x)
          true).toReal ≤ 1 / 8) :
    1 - x.length * (3 / 4 : ℝ) ^ m ≤
      (Cslib.ProbComp.eval (Cslib.Crypto.glDecode pred x.length m) x).toReal := by
  have halgebra : ∀ (i : Fin x.length) (R : List Bool), R.length = x.length →
      Bool.xor (Cslib.BitString.listDot R x)
        (Cslib.BitString.listDot (Cslib.Crypto.flipAt i.val R) x) = x.getD i.val false := by
    intro i R hR
    exact glDecode_vote_inner_xor x i R hR
  have huniform : ∀ i : Fin x.length,
      (Cslib.BitString.uniformList x.length).map (Cslib.Crypto.flipAt i.val) =
        Cslib.BitString.uniformList x.length := by
    intro i
    exact uniformList_flipAt x i
  have hvote := glVote_error_le_quarter_of_predictor pred x hpred halgebra huniform
  have hmajority : ∀ i : Fin x.length,
      ((Cslib.ProbComp.eval (Cslib.Crypto.glMajority pred x.length m i.val)).toOuterMeasure
        {b | b ≠ x.getD i.val false}).toReal ≤ (3 / 4 : ℝ) ^ m := by
    intro i
    exact glMajority_error_le_pow_of_vote_error pred x m i (hvote i)
  have hfailure := glDecode_error_le_card_mul_of_majority_error pred x m hmajority
  let decoder := Cslib.ProbComp.eval (Cslib.Crypto.glDecode pred x.length m)
  have heq : ({y | y = x} : Set (List Bool)) = {x} := by
    ext y
    simp
  have hsum : (decoder.toOuterMeasure {y | y = x}).toReal +
      (decoder.toOuterMeasure {y | y ≠ x}).toReal = 1 := by
    have hc := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl decoder {y | y = x}
    have hset : ({y | y = x} : Set (List Bool))ᶜ = {y | y ≠ x} := by
      ext y
      simp
    rw [hset] at hc
    rw [heq] at hc
    simpa only [heq] using hc
  have hsuccess : (decoder x).toReal +
      (decoder.toOuterMeasure {y | y ≠ x}).toReal = 1 := by
    rw [← PMF.toOuterMeasure_apply_singleton, ← heq]
    exact hsum
  change 1 - x.length * (3 / 4 : ℝ) ^ m ≤ (decoder x).toReal
  linarith

namespace AltProtocol

/-- A key guesser for `Q` from a key guesser `G₁` for `Q.glBit L`: decode the key with `L κ`
coordinates and `4 (L κ + κ)` vote pairs, predicting `⟨R, key⟩` by running `G₁` on the transcript
extended by the padding and `glInterleave R`. -/
noncomputable def glGuesser (Q : AltProtocol) (L : ℕ → ℕ)
    (G₁ : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) :
    KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool) :=
  fun κ t => glDecode
    (fun R => (fun g => g.headD false) <$>
      G₁ κ (t ++ List.replicate (Q.rounds κ % 2) false ++ glInterleave R))
    (L κ) (4 * (L κ + κ))

private theorem isPPT_glGuesser_input {Q : AltProtocol} (hQ : Q.IsPoly) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (p.1.1, p.1.2 ++ List.replicate (Q.rounds p.1.1 % 2) false ++
          Cslib.Crypto.glInterleave p.2))
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
  have hκ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      (encProd (encProd encUnary encBits) encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encProd encUnary encBits) encBits)
  have ht : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.1.2)
      (encProd (encProd encUnary encBits) encBits) encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encProd encUnary encBits) encBits)
  have hR : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.2)
      (encProd (encProd encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.snd (encProd encUnary encBits) encBits
  have hmod : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => Q.rounds p.1.1 % 2)
      (encProd (encProd encUnary encBits) encBits) encUnary := by
    exact ComputableInPolyTime.unary_mod'
      (hQ.1.comp hκ) (ComputableInPolyTime.const 2)
  have hpad : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => List.replicate (Q.rounds p.1.1 % 2) false)
      (encProd (encProd encUnary encBits) encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hmod
  have hgl : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => Cslib.Crypto.glInterleave p.2)
      (encProd (encProd encUnary encBits) encBits) encBits := by
    have hInterleave : ComputableInPolyTime (fun R : List Bool => Cslib.Crypto.glInterleave R)
        encBits encBits := by
      unfold Cslib.Crypto.glInterleave
      exact ComputableInPolyTime.flatMapToBitsWithInput
        (hlist := ComputableInPolyTime.bitsToList) (hf := by polytime)
    exact hInterleave.comp hR
  have hword : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        p.1.2 ++ List.replicate (Q.rounds p.1.1 % 2) false ++
          Cslib.Crypto.glInterleave p.2)
      (encProd (encProd encUnary encBits) encBits) encBits := by
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend ht hpad) hgl
  exact hκ.prod hword

/-- The guesser `Q.glGuesser L G₁` is probabilistic polynomial-time when `Q`, `L` and `G₁`
are. -/
theorem isPPT_glGuesser {Q : AltProtocol} (hQ : Q.IsPoly) {L : ℕ → ℕ}
    (hL : Turing.MultiTapeTM.ComputableInPolyTime L
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    {G₁ : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    (hG₁ : G₁.IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits)) :
    (Q.glGuesser L G₁).IsPPT Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) := by
  have hG : Cslib.Probability.IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => G₁ p.1 p.2) := by
    change Cslib.Probability.IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => id <$> G₁ p.1 p.2) at hG₁
    simpa only [id_map] using hG₁
  have hpred : Cslib.Probability.IsPPTOn
      (encProd (encProd encUnary encBits) encBits) encBool
      (fun p : (ℕ × List Bool) × List Bool =>
        (fun g => g.headD false) <$> G₁ p.1.1
          (p.1.2 ++ List.replicate (Q.rounds p.1.1 % 2) false ++
            Cslib.Crypto.glInterleave p.2)) := by
    exact (hG.preprocess (isPPT_glGuesser_input hQ)).map
      (((ComputableInPolyTime.bitsGetD false).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))).of_enc_eq fun b => by
          simp only [List.headD_eq_getD, Function.comp_apply])
  have hL' : ComputableInPolyTime (fun p : ℕ × List Bool => L p.1)
      (encProd encUnary encBits) encUnary :=
    hL.comp (ComputableInPolyTime.fst encUnary encBits)
  have hm : ComputableInPolyTime (fun p : ℕ × List Bool => 4 * (L p.1 + p.1))
      (encProd encUnary encBits) encUnary := by
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.unary_add' hL'
        (ComputableInPolyTime.fst encUnary encBits))
  have hdecode := Cslib.Crypto.isPPTOn_glDecode
    (α := ℕ × List Bool) (input := encProd encUnary encBits)
    (pred := fun p R => (fun g => g.headD false) <$> G₁ p.1
      (p.2 ++ List.replicate (Q.rounds p.1 % 2) false ++ Cslib.Crypto.glInterleave R))
    (L := fun p => L p.1) (m := fun p => 4 * (L p.1 + p.1)) hpred hL' hm
  change Cslib.Probability.IsPPTOn (encProd encUnary encBits) encBits
    (fun p => (id : List Bool → List Bool) <$> (Q.glGuesser L G₁) p.1 p.2)
  simpa only [AltProtocol.glGuesser, id_map] using hdecode

/-- The average predictor error is at most the failure probability of the
Goldreich--Levin guesser. -/
private theorem glGuesser_average_error_le_failure (Q : AltProtocol)
    {L : ℕ → ℕ}
    (G₁ : Cslib.Crypto.KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (κ : ℕ) :
    (∑' o, (Q.toKeyExchange.execute κ o).toReal *
      (((Cslib.BitString.uniformList (L κ)).bind fun R =>
        (Cslib.ProbComp.eval
          ((fun g => g.headD false) <$> G₁ κ
            (o.transcript ++ List.replicate (Q.rounds κ % 2) false ++
              Cslib.Crypto.glInterleave R))).map
            (fun b => b != Cslib.BitString.listDot R o.aliceKey)) true).toReal) ≤
      1 - (Cslib.Crypto.Game.succProbability
        ((Q.glBit L).toKeyExchange.anonKEGame G₁ κ) : ℝ) := by
  classical
  let ρ := Q.toKeyExchange.execute κ
  let μ := fun (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) =>
    (Cslib.BitString.uniformList (L κ)).bind fun R =>
      (Cslib.ProbComp.eval
        (G₁ κ (o.transcript ++ List.replicate (Q.rounds κ % 2) false ++
          Cslib.Crypto.glInterleave R))).map fun g => (R, g)
  let errMap := fun (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))
      (p : List Bool × List Bool) =>
    p.2.headD false != Cslib.BitString.listDot p.1 o.aliceKey
  let winMap := fun (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))
      (p : List Bool × List Bool) =>
    decide (p.2 = [Cslib.BitString.listDot p.1 o.aliceKey])
  let bad := fun o => {p | errMap o p = true}
  let win := fun o => {p | winMap o p = true}
  let e := fun (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) =>
    (((Cslib.BitString.uniformList (L κ)).bind fun R =>
      (Cslib.ProbComp.eval
        ((fun g => g.headD false) <$> G₁ κ
          (o.transcript ++ List.replicate (Q.rounds κ % 2) false ++
            Cslib.Crypto.glInterleave R))).map
          (fun b => b != Cslib.BitString.listDot R o.aliceKey)) true)
  let s := fun o => ((μ o).map (winMap o)) true
  have herrEq (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
      e o = (μ o).toOuterMeasure (bad o) := by
    have hdist :
        (Cslib.BitString.uniformList (L κ)).bind (fun R =>
          (Cslib.ProbComp.eval
            ((fun g => g.headD false) <$> G₁ κ
              (o.transcript ++ List.replicate (Q.rounds κ % 2) false ++
                Cslib.Crypto.glInterleave R))).map
            (fun b => b != Cslib.BitString.listDot R o.aliceKey)) =
        (μ o).map (errMap o) := by
      simp [μ, errMap, Cslib.ProbComp.eval_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    dsimp [e]
    calc
      _ = ((Cslib.BitString.uniformList (L κ)).bind fun R =>
          (Cslib.ProbComp.eval
            ((fun g => g.headD false) <$> G₁ κ
              (o.transcript ++ List.replicate (Q.rounds κ % 2) false ++
                Cslib.Crypto.glInterleave R))).map
            (fun b => b != Cslib.BitString.listDot R o.aliceKey)).toOuterMeasure {true} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ = ((μ o).map (errMap o)).toOuterMeasure {true} := by rw [hdist]
      _ = (μ o).toOuterMeasure (bad o) := by
        rw [PMF.toOuterMeasure_map_apply]
        congr 1
  have hsEq (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
      s o = (μ o).toOuterMeasure (win o) := by
    dsimp [s]
    calc
      _ = ((μ o).map (winMap o)).toOuterMeasure {true} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ = (μ o).toOuterMeasure (win o) := by
        rw [PMF.toOuterMeasure_map_apply]
        congr 1
  have hlocal (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
      e o + s o ≤ 1 := by
    have hsubset : bad o ⊆ (win o)ᶜ := by
      intro p hp hwin
      change p.2.headD false != Cslib.BitString.listDot p.1 o.aliceKey at hp
      change winMap o p = true at hwin
      have hkey : p.2 = [Cslib.BitString.listDot p.1 o.aliceKey] := by
        simpa [winMap] using hwin
      rw [hkey] at hp
      simp at hp
    have hmono := (μ o).toOuterMeasure.mono hsubset
    rw [herrEq o, hsEq o]
    calc
      (μ o).toOuterMeasure (bad o) + (μ o).toOuterMeasure (win o) ≤
          (μ o).toOuterMeasure (win o)ᶜ + (μ o).toOuterMeasure (win o) :=
        add_le_add hmono le_rfl
      _ = 1 := by
        rw [add_comm]
        exact Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal (μ o) (win o)
  have hgame :
      (Q.glBit L).toKeyExchange.anonKEGame G₁ κ =
        ρ.bind fun o => (μ o).map (winMap o) := by
    simp only [Cslib.Crypto.KeyExchange.anonKEGame, Cslib.Crypto.Game.withSetup,
      execute_glBit, List.append_assoc, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      PMF.map_bind, PMF.map_comp, winMap, μ]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro o ho
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro R hR
    rw [← PMF.bind_pure_comp]
    simpa only [Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure,
      Function.comp_def] using congrArg (fun t => (G₁ κ t).eval.bind fun a =>
      PMF.pure (decide (a = [Cslib.BitString.listDot R o.aliceKey])))
      (List.append_assoc o.transcript (List.replicate (Q.rounds κ % 2) false)
        (Cslib.Crypto.glInterleave R)).symm
  have hsum :
      (∑' o, ρ o * e o) + (∑' o, ρ o * s o) ≤ 1 := by
    calc
      _ = ∑' o, (ρ o * e o + ρ o * s o) := by rw [← tsum_add]
      _ ≤ ∑' o, ρ o := by
        refine tsum_le_tsum fun o => ?_
        calc
          ρ o * e o + ρ o * s o = ρ o * (e o + s o) := by rw [mul_add]
          _ ≤ ρ o * 1 := mul_le_mul_of_nonneg_left (hlocal o) (by positivity)
          _ = ρ o := by simp
      _ = 1 := ρ.tsum_coe
  have hsumReal :
      (∑' o, ρ o * e o).toReal + (∑' o, ρ o * s o).toReal ≤ 1 := by
    have he : ∑' o, ρ o * e o ≤ 1 := by
      calc
        ∑' o, ρ o * e o ≤ (∑' o, ρ o * e o) + (∑' o, ρ o * s o) := le_add_right le_rfl
        _ ≤ 1 := hsum
    have hs : ∑' o, ρ o * s o ≤ 1 := by
      calc
        ∑' o, ρ o * s o ≤ (∑' o, ρ o * e o) + (∑' o, ρ o * s o) := le_add_left le_rfl
        _ ≤ 1 := hsum
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hsum
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top he)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hs), ENNReal.toReal_one] at hreal
    exact hreal
  have herrConv :
      (∑' o, (ρ o).toReal * (e o).toReal) = (∑' o, ρ o * e o).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun o => ENNReal.mul_ne_top (ρ.apply_ne_top o)
      (PMF.apply_ne_top _ _))]
    exact tsum_congr fun o => (ENNReal.toReal_mul).symm
  have hsuccConv :
      (∑' o, (ρ o).toReal * (s o).toReal) = (∑' o, ρ o * s o).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun o => ENNReal.mul_ne_top (ρ.apply_ne_top o)
      (PMF.apply_ne_top _ _))]
    exact tsum_congr fun o => (ENNReal.toReal_mul).symm
  have hsuccAvg :
      (((Q.glBit L).toKeyExchange.anonKEGame G₁ κ) true).toReal =
        ∑' o, (ρ o).toReal * (s o).toReal := by
    rw [hgame, Cslib.Probability.PMF.bind_apply_toReal_tsum]
  have hsumReal' := hsumReal
  rw [← herrConv, ← hsuccConv, ← hsuccAvg] at hsumReal'
  change (∑' o, (ρ o).toReal * (e o).toReal) ≤
    1 - (Cslib.Crypto.Game.succProbability
      ((Q.glBit L).toKeyExchange.anonKEGame G₁ κ) : ℝ)
  rw [Cslib.Crypto.Game.coe_succProbability]
  linarith

/-- Markov's inequality bounds the mass of outcomes with error above `1/8` by eight times
the average. -/
private theorem error_gt_eighth_mass_le_eight_average {α : Type*} (ρ : PMF α)
    (err : α → ℝ) (ε : ℝ) (h₀ : ∀ a, 0 ≤ err a) (h₁ : ∀ a, err a ≤ 1)
    (havg : (∑' a, (ρ a).toReal * err a) ≤ ε) :
    (ρ.toOuterMeasure {a | (1 / 8 : ℝ) < err a}).toReal ≤ 8 * ε := by
  have hmarkov :
      ENNReal.ofReal (1 / 8 : ℝ) *
        ρ.toOuterMeasure {a | ENNReal.ofReal (1 / 8 : ℝ) ≤ ENNReal.ofReal (err a)} ≤
        ∑' a, ρ a * ENNReal.ofReal (err a) := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : (1 / 8 : ℝ) ≤ err a
    · have hmem : a ∈
          {a' : α | ENNReal.ofReal (1 / 8 : ℝ) ≤ ENNReal.ofReal (err a')} := by
        change ENNReal.ofReal (1 / 8 : ℝ) ≤ ENNReal.ofReal (err a)
        exact (ENNReal.ofReal_le_ofReal_iff (h₀ a)).2 ha
      rw [Set.indicator_of_mem hmem]
      calc
        ENNReal.ofReal (1 / 8 : ℝ) * ρ a =
            ρ a * ENNReal.ofReal (1 / 8 : ℝ) := mul_comm _ _
        _ ≤ ρ a * ENNReal.ofReal (err a) :=
          mul_le_mul_of_nonneg_left
            ((ENNReal.ofReal_le_ofReal_iff (h₀ a)).2 ha) (by positivity)
    · have hmem : a ∉
          {a' : α | ENNReal.ofReal (1 / 8 : ℝ) ≤ ENNReal.ofReal (err a')} := by
        intro hm
        exact ha ((ENNReal.ofReal_le_ofReal_iff (h₀ a)).1 hm)
      simp only [Set.indicator_of_notMem hmem, mul_zero]
      positivity
  have hne : (∑' a, ρ a * ENNReal.ofReal (err a)) ≠ (⊤ : ENNReal) := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc
      ∑' a, ρ a * ENNReal.ofReal (err a) ≤ ∑' a, ρ a :=
        tsum_le_tsum fun a =>
          mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (h₁ a))
      _ = 1 := ρ.tsum_coe
  have hreal := ENNReal.toReal_mono hne hmarkov
  have hset :
      {a | ENNReal.ofReal (1 / 8 : ℝ) ≤ ENNReal.ofReal (err a)} =
        {a | (1 / 8 : ℝ) ≤ err a} := by
    ext a
    exact ENNReal.ofReal_le_ofReal_iff (h₀ a)
  rw [hset, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8),
    ENNReal.tsum_toReal_eq (fun a =>
      ENNReal.mul_ne_top (ρ.apply_ne_top a) ENNReal.ofReal_ne_top)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h₀ _)] at hreal
  have hsubset : {a | (1 / 8 : ℝ) < err a} ⊆ {a | (1 / 8 : ℝ) ≤ err a} := by
    intro a ha
    change (1 / 8 : ℝ) < err a at ha
    exact le_of_lt ha
  have hbad :
      (ρ.toOuterMeasure {a | (1 / 8 : ℝ) < err a}).toReal ≤
        (ρ.toOuterMeasure {a | (1 / 8 : ℝ) ≤ err a}).toReal := by
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top ρ _) ?_
    exact ρ.toOuterMeasure.mono hsubset
  have hwide :
      (ρ.toOuterMeasure {a | (1 / 8 : ℝ) ≤ err a}).toReal ≤
        (∑' a, (ρ a).toReal * err a) / (1 / 8 : ℝ) := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 8)).2
    nlinarith [hreal]
  calc
    (ρ.toOuterMeasure {a | (1 / 8 : ℝ) < err a}).toReal ≤
        (ρ.toOuterMeasure {a | (1 / 8 : ℝ) ≤ err a}).toReal := hbad
    _ ≤ (∑' a, (ρ a).toReal * err a) / (1 / 8 : ℝ) := hwide
    _ = 8 * (∑' a, (ρ a).toReal * err a) := by ring
    _ ≤ 8 * ε := mul_le_mul_of_nonneg_left havg (by norm_num)

/-- With `4 (L + κ)` vote pairs, `L (3/4)^(4(L+κ))` is at most `2^-κ`. -/
private theorem decode_error_tail_le_pow (L κ : ℕ) :
    (L : ℝ) * (3 / 4 : ℝ) ^ (4 * (L + κ)) ≤ (2 : ℝ)⁻¹ ^ κ := by
  have hbase : (3 / 4 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) := by norm_num
  have hpow : (3 / 4 : ℝ) ^ (4 * (L + κ)) ≤ (1 / 2 : ℝ) ^ (L + κ) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hbase _
  have hnat : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have hcast : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
  have hfactor : (L : ℝ) * (1 / 2 : ℝ) ^ L ≤ 1 := by
    calc
      (L : ℝ) * (1 / 2 : ℝ) ^ L ≤ (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ L :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  calc
    (L : ℝ) * (3 / 4 : ℝ) ^ (4 * (L + κ)) ≤
        (L : ℝ) * (1 / 2 : ℝ) ^ (L + κ) :=
      mul_le_mul_of_nonneg_left hpow (by exact_mod_cast Nat.zero_le L)
    _ = ((L : ℝ) * (1 / 2 : ℝ) ^ L) * (1 / 2 : ℝ) ^ κ := by
      rw [pow_add]
      ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ κ :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = (2 : ℝ)⁻¹ ^ κ := by norm_num [one_div]

/-- A predictor with error at most `1/8` is decoded with probability at least `1 - 2^-κ`. -/
private theorem decode_success_of_error_le_eighth
    (pred : List Bool → Cslib.ProbComp Bool) (x : List Bool) (κ : ℕ)
    (hpred : (((Cslib.BitString.uniformList x.length).bind fun R =>
      (Cslib.ProbComp.eval (pred R)).map
        (fun b => b != Cslib.BitString.listDot R x)) true).toReal ≤ 1 / 8) :
    1 - (2 : ℝ)⁻¹ ^ κ ≤
      ((Cslib.ProbComp.eval
        (Cslib.Crypto.glDecode pred x.length (4 * (x.length + κ)))) x).toReal := by
  have hdecode := Cslib.Crypto.glDecode_correct pred x (4 * (x.length + κ)) hpred
  have htail := decode_error_tail_le_pow x.length κ
  linarith

/-- Low-error outcomes contribute their mass times the decoder guarantee to overall success. -/
private theorem glGuesser_success_of_good_outcomes
    (Q : AltProtocol) {L : ℕ → ℕ}
    (G₁ : Cslib.Crypto.KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (κ : ℕ)
    (err : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) → ℝ)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hdecode : ∀ o ∈ (Q.toKeyExchange.execute κ).support, err o ≤ 1 / 8 →
      1 - δ ≤ (((Cslib.ProbComp.eval (Q.glGuesser L G₁ κ o.transcript)).toOuterMeasure
        {g | g = o.aliceKey}).toReal)) :
    1 - ((Q.toKeyExchange.execute κ).toOuterMeasure {o | (1 / 8 : ℝ) < err o}).toReal - δ ≤
      (Cslib.Crypto.Game.succProbability
        (Q.toKeyExchange.anonKEGame (Q.glGuesser L G₁) κ) : ℝ) := by
  let ρ := Q.toKeyExchange.execute κ
  let bad : Set (Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :=
    {o | (1 / 8 : ℝ) < err o}
  let good := badᶜ
  let kernel (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) : PMF Bool :=
    (Cslib.ProbComp.eval (Q.glGuesser L G₁ κ o.transcript)).map
      (fun g => decide (g = o.aliceKey))
  have hkernel (o) : (kernel o).toOuterMeasure {true} =
      (Cslib.ProbComp.eval (Q.glGuesser L G₁ κ o.transcript)).toOuterMeasure
        {g | g = o.aliceKey} := by
    dsimp [kernel]
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext g
    simp
  have hgood : 1 - (ρ.toOuterMeasure bad).toReal ≤ (ρ.toOuterMeasure good).toReal := by
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ρ bad
    dsimp [good]
    linarith
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
    ρ kernel good {true} (sub_nonneg.mpr hδ₁) hgood (by
      intro o ho hgood
      have hgood' : err o ≤ 1 / 8 := by
        change o ∉ bad at hgood
        change ¬ (1 / 8 : ℝ) < err o at hgood
        exact le_of_not_gt hgood
      rw [hkernel o]
      exact hdecode o ho hgood')
  have hkernelEq :
      (Q.toKeyExchange.execute κ).bind (fun o =>
        (Cslib.ProbComp.eval (Q.glGuesser L G₁ κ o.transcript)).bind
          (fun g => PMF.pure (decide (g = o.aliceKey)))) = ρ.bind kernel := by
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro o ho
    change PMF.bind _ (fun g => PMF.pure (decide (g = o.aliceKey))) = _
    simpa only [Function.comp_def] using
      (PMF.bind_pure_comp (fun g => decide (g = o.aliceKey))
        (Cslib.ProbComp.eval (Q.glGuesser L G₁ κ o.transcript)))
  have hgame :
      (Cslib.Crypto.Game.succProbability
        (Q.toKeyExchange.anonKEGame (Q.glGuesser L G₁) κ) : ℝ) =
        ((ρ.bind kernel).toOuterMeasure {true}).toReal := by
    rw [Cslib.Crypto.Game.coe_succProbability, Cslib.Crypto.KeyExchange.anonKEGame,
      Cslib.Crypto.Game.withSetup]
    simp only [Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure]
    rw [PMF.toOuterMeasure_apply_singleton]
    change ((Q.toKeyExchange.execute κ).bind (fun o =>
      (Cslib.ProbComp.eval (Q.glGuesser L G₁ κ o.transcript)).bind
        (fun g => PMF.pure (decide (g = o.aliceKey)))) true).toReal =
      ((ρ.bind kernel) true).toReal
    exact congrArg (fun μ : PMF Bool => (μ true).toReal) hkernelEq
  have hbad₀ : 0 ≤ (ρ.toOuterMeasure bad).toReal := ENNReal.toReal_nonneg
  have hproduct : 1 - (ρ.toOuterMeasure bad).toReal - δ ≤
      (1 - δ) * (1 - (ρ.toOuterMeasure bad).toReal) := by
    nlinarith [mul_nonneg hδ₀ hbad₀]
  calc
    1 - (ρ.toOuterMeasure bad).toReal - δ ≤
        (1 - δ) * (1 - (ρ.toOuterMeasure bad).toReal) := hproduct
    _ ≤ ((ρ.bind kernel).toOuterMeasure {true}).toReal := by
      simpa only [mul_comm] using hbind
    _ = (Cslib.Crypto.Game.succProbability
        (Q.toKeyExchange.anonKEGame (Q.glGuesser L G₁) κ) : ℝ) := hgame.symm

/-- If the keys of `Q` have length `L κ`, the reduced guesser succeeds against `Q` with
probability at least `1 - 8 (1 - s₁) - 2^{-κ}`, where `s₁` is the success probability of `G₁`
against `Q.glBit L`. -/
theorem succ_glGuesser_ge (Q : AltProtocol)
    {L : ℕ → ℕ} (hlen : Q.KeyLength L)
    (G₁ : Cslib.Crypto.KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (κ : ℕ) :
    1 - 8 * (1 - (Cslib.Crypto.Game.succProbability
        ((Q.glBit L).toKeyExchange.anonKEGame G₁ κ) : ℝ)) - (2 : ℝ)⁻¹ ^ κ ≤
      (Cslib.Crypto.Game.succProbability
        (Q.toKeyExchange.anonKEGame (Q.glGuesser L G₁) κ) : ℝ) := by
  let ρ := Q.toKeyExchange.execute κ
  let err : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) → ℝ := fun o =>
    (((Cslib.BitString.uniformList (L κ)).bind fun R =>
      (Cslib.ProbComp.eval
        ((fun g => g.headD false) <$> G₁ κ
          (o.transcript ++ List.replicate (Q.rounds κ % 2) false ++
            Cslib.Crypto.glInterleave R))).map
          (fun b => b != Cslib.BitString.listDot R o.aliceKey)) true).toReal
  have herr₀ (o) : 0 ≤ err o := ENNReal.toReal_nonneg
  have herr₁ (o) : err o ≤ 1 := by
    exact Cslib.Probability.PMF.toReal_apply_le_one _ true
  have havg : (∑' o, (ρ o).toReal * err o) ≤
      1 - (Cslib.Crypto.Game.succProbability
        ((Q.glBit L).toKeyExchange.anonKEGame G₁ κ) : ℝ) := by
    simpa only [ρ, err] using glGuesser_average_error_le_failure Q G₁ κ
  have hbad := error_gt_eighth_mass_le_eight_average ρ err
    (1 - (Cslib.Crypto.Game.succProbability
      ((Q.glBit L).toKeyExchange.anonKEGame G₁ κ) : ℝ)) herr₀ herr₁ havg
  have hkeylen (o) (ho : o ∈ ρ.support) : o.aliceKey.length = L κ := by
    change o ∈ (Q.toKeyExchange.execute κ).support at ho
    change o ∈ ((Cslib.BitString.uniformList (Q.coinsA κ)).bind fun rA =>
      (Cslib.BitString.uniformList (Q.coinsB κ)).bind fun rB =>
        PMF.pure ⟨(Q.run κ [] [] rA rB).1,
          (Q.run κ [] [] rA rB).2.1, (Q.run κ [] [] rA rB).2.2⟩).support at ho
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
    rcases ho with ⟨rA, hrA, rB, hrB, rfl⟩
    exact (hlen κ rA rB
      (Cslib.BitString.length_of_mem_support_uniformList hrA)
      (Cslib.BitString.length_of_mem_support_uniformList hrB)).1
  have hdecode (o) (ho : o ∈ ρ.support) (he : err o ≤ 1 / 8) :
      1 - (2 : ℝ)⁻¹ ^ κ ≤
        (((Cslib.ProbComp.eval (Q.glGuesser L G₁ κ o.transcript)).toOuterMeasure
          {g | g = o.aliceKey}).toReal) := by
    let pred : List Bool → Cslib.ProbComp Bool := fun R =>
      (fun g => g.headD false) <$> G₁ κ
        (o.transcript ++ List.replicate (Q.rounds κ % 2) false ++
          Cslib.Crypto.glInterleave R)
    have hpred : (((Cslib.BitString.uniformList o.aliceKey.length).bind fun R =>
        (Cslib.ProbComp.eval (pred R)).map
          (fun b => b != Cslib.BitString.listDot R o.aliceKey)) true).toReal ≤ 1 / 8 := by
      simpa only [err, pred, hkeylen o ho] using he
    have h := decode_success_of_error_le_eighth pred o.aliceKey κ hpred
    have hfun : Q.glGuesser L G₁ κ o.transcript =
        Cslib.Crypto.glDecode pred (L κ) (4 * (L κ + κ)) := by
      rfl
    simpa only [hkeylen o ho, hfun, Set.ofPred_eq_eq_singleton,
      PMF.toOuterMeasure_apply_singleton] using h
  have htotal := glGuesser_success_of_good_outcomes Q G₁ κ err
    ((2 : ℝ)⁻¹ ^ κ) (by positivity)
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ ≤ 1)) hdecode
  have htotal' :
      1 - 8 * (1 - (Cslib.Crypto.Game.succProbability
          ((Q.glBit L).toKeyExchange.anonKEGame G₁ κ) : ℝ)) - (2 : ℝ)⁻¹ ^ κ ≤
        (Cslib.Crypto.Game.succProbability
          (Q.toKeyExchange.anonKEGame (Q.glGuesser L G₁) κ) : ℝ) := by
    linarith
  exact htotal'

private lemma guessBound_glBit_dyadic_le (β : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((2 : ℝ)⁻¹) ^ n ≤ (n : ℝ) ^ (-β) / 5 := by
  let k : ℕ := ⌈β⌉₊ + 1
  have hk : β ≤ (k : ℝ) - 1 := by
    dsimp [k]
    have hceil : β ≤ (⌈β⌉₊ : ℝ) := Nat.le_ceil β
    push_cast
    linarith
  have hexp : 1 ≤ (k : ℝ) - β := by linarith
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 : NNReal) ^ n)⁻¹ ≤ 1 / (n : NNReal) ^ k :=
    (negligible_iff_eventually_le_inv_pow.mp negligible_inv_two_pow) k
  filter_upwards [hsmall, Filter.eventually_ge_atTop (5 : ℕ)] with n hsmall hn
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hsmallR : ((2 : ℝ)⁻¹) ^ n ≤ 1 / (n : ℝ) ^ k := by
    simpa only [inv_pow] using
      (show ((2 : ℝ) ^ n)⁻¹ ≤ 1 / (n : ℝ) ^ k by exact_mod_cast hsmall)
  have hfactor : (5 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ) - β) := by
    calc
      (5 : ℝ) ≤ (n : ℝ) := hnR
      _ = (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (n : ℝ) ^ ((k : ℝ) - β) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have hiden : (n : ℝ) ^ k =
      (n : ℝ) ^ ((k : ℝ) - β) * (n : ℝ) ^ β := by
    calc
      (n : ℝ) ^ k = (n : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (n : ℝ) ^ (((k : ℝ) - β) + β) := by congr 1; ring
      _ = (n : ℝ) ^ ((k : ℝ) - β) * (n : ℝ) ^ β := Real.rpow_add hnpos _ _
  have hprod : 5 * (n : ℝ) ^ β ≤ (n : ℝ) ^ k := by
    rw [hiden]
    exact mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg (le_of_lt hnpos) β)
  have hrecip : 1 / (n : ℝ) ^ k ≤ 1 / (5 * (n : ℝ) ^ β) :=
    one_div_le_one_div_of_le (by positivity) hprod
  calc
    ((2 : ℝ)⁻¹) ^ n ≤ 1 / (n : ℝ) ^ k := hsmallR
    _ ≤ 1 / (5 * (n : ℝ) ^ β) := hrecip
    _ = (n : ℝ) ^ (-β) / 5 := by
      rw [Real.rpow_neg (le_of_lt hnpos) β]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hnpos β)]

/-- The guessing bound `1 - κ^{-β}` for `Q` gives the guessing bound `1 - κ^{-β}/10` for
`Q.glBit L`. -/
theorem guessBound_glBit
    {Q : AltProtocol} (hQ : Q.IsPoly) {L : ℕ → ℕ} (hlen : Q.KeyLength L)
    (hL : Turing.MultiTapeTM.ComputableInPolyTime L
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) {β : ℝ}
    (h : Q.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β))) :
    (Q.glBit L).toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β) / 10) := by
  intro G₁ hG₁
  have hG : (Q.glGuesser L G₁).IsPPT Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) := isPPT_glGuesser hQ hL hG₁
  have hbound := h (Q.glGuesser L G₁) hG
  have hsmall := guessBound_glBit_dyadic_le β
  have hsucc := succ_glGuesser_ge Q hlen G₁
  filter_upwards [hbound, hsmall] with κ hboundκ hsmallκ
  have hsmallκ' : ((2 : ℝ)⁻¹) ^ κ ≤ (κ : ℝ) ^ (-β) / 5 := by
    simpa only [inv_pow] using hsmallκ
  have hsuccess := hsucc κ
  change (Cslib.Crypto.Game.succProbability
      ((Q.glBit L).toKeyExchange.anonKEGame G₁ κ) : ℝ) ≤
    1 - (κ : ℝ) ^ (-β) / 10
  linarith

end AltProtocol

end Cslib.Crypto
