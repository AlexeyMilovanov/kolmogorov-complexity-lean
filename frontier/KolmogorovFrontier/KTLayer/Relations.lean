/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
public import KolmogorovFrontier.Shared.RandomAccess
public import KolmogorovFrontier.Shared.RAMeasures
import KolmogorovFrontier.KTLayer.Basic
import KolmogorovFrontier.KTLayer.Simulator
import KolmogorovFrontier.Shared.IoPromise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# `KT` against `K`, `K^t` and Levin's `Kt`

An ordinary multi-tape machine becomes a random-access program by placing its description in the
base of a random-access description without query instructions. Hence a polynomial-time per-bit
decider with advice `w` gives `KT(x) ≤ |w| + poly(|w| + size |x|)`; in particular
`KT ≤ K^t + poly(K^t + t)` and `KT ≤ 2^{O(Kt)}`. Conversely, a printer that queries a good
random-access program bit by bit, using the polynomial-time simulator, shows
`K^{c (|x| + 1)^d}(x) ≤ KT(x) + c`, whence `K ≤ KT + c`, `Kt ≤ KT + O(log |x|)` and
`Kt ≤ O(KT)`.

## Main definitions

* `Cslib.Kolmogorov.compiledRA`, `Cslib.Kolmogorov.compiledProg`: ordinary machines as
  random-access programs.
* `Cslib.Kolmogorov.printerStep`: the printer loop.

## Main results

* `Cslib.Kolmogorov.exists_KT_le_of_computableInPolyTime`: the lift from per-bit deciders.
* `Cslib.Kolmogorov.exists_KT_le_timeBoundedAt`, `Cslib.Kolmogorov.exists_KT_le_two_pow_levinKt`.
* `Cslib.Kolmogorov.exists_timeBoundedAt_le_KT`, `Cslib.Kolmogorov.exists_plain_le_KT`,
  `Cslib.Kolmogorov.exists_levinKt_le_KT`, `Cslib.Kolmogorov.exists_levinKt_le_mul_KT`.

## References

* E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, D. Ronneburger, *Power from Random
  Strings*, SICOMP 35(6):1467–1493, 2006.
* E. Allender, *When Worlds Collide: Derandomization, Lower Bounds, and Kolmogorov Complexity*,
  FSTTCS 2001, LNCS 2245.
-/

public section

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- The random-access description of an ordinary binary machine: both flags off, no query
instructions, and the machine's description as the base. -/
noncomputable def compiledRA {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : Turing.MultiTapeTM k Bool State) : RADesc :=
  ⟨false, false, [], desc eS eBit tm⟩

/-- The random-access program running the ordinary machine `tm` with data `w`. -/
noncomputable def compiledProg {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : Turing.MultiTapeTM k Bool State) (w : List Bool) : List Bool :=
  Cslib.Encoding.delimit (eRADesc (compiledRA eS tm)) ++ w

/-- A per-bit run of the compiled program is the run of the ordinary machine on the per-bit input:
it has halted iff the machine has halted, and accepts iff the machine's output is `[true]`. -/
theorem raAccept_compiledProg {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : Turing.MultiTapeTM k Bool State) (A : Set (List Bool)) (y w : List Bool) (j : ℕ)
    (b : Option Bool) (t : ℕ) :
    raAccept A y (compiledProg eS tm w) j b t =
      if (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).state.isNone then
        some (decide ((tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).output = [true]))
      else none := by
  simp only [raAccept, compiledProg, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append, decodeRADesc_eRADesc, compiledRA]
  let q := (encRAInput ((j, b), w)).map eBit
  have hrun := Turing.MultiTapeTM.Universal.RADesc.runFor_of_extra_nil
    (desc eS eBit tm) w y A q t
  have hsim := Turing.MultiTapeTM.Universal.simulate_desc eS eBit tm
    (encRAInput ((j, b), w)) t
  have hstate :
      ((⟨false, false, [], desc eS eBit tm⟩ : RADesc).runFor w y A q t).ordinary.state.isNone =
        (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).state.isNone := by
    calc
      _ = ((Turing.MultiTapeTM.Universal.stepOut (desc eS eBit tm) q)^[t]
          (Turing.MultiTapeTM.Universal.init (desc eS eBit tm), [])).1.state.isNone := by
        exact congrArg (fun z : Turing.MultiTapeTM.Universal.SCfg × List ℕ => z.1.state.isNone)
          hrun
      _ = (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).state.isNone := by
        simpa [Turing.MultiTapeTM.Universal.simulate, q] using congrArg Prod.snd hsim
  have houtput :
      ((⟨false, false, [], desc eS eBit tm⟩ : RADesc).runFor w y A q t).output =
        (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).output.map eBit := by
    calc
      _ = ((Turing.MultiTapeTM.Universal.stepOut (desc eS eBit tm) q)^[t]
          (Turing.MultiTapeTM.Universal.init (desc eS eBit tm), [])).2 := by
        exact congrArg (fun z : Turing.MultiTapeTM.Universal.SCfg × List ℕ => z.2) hrun
      _ = (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).output.map eBit := by
        simpa [Turing.MultiTapeTM.Universal.simulate, q] using congrArg Prod.fst hsim
  have hmap :
      (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).output.map eBit = [eBit true] ↔
        (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).output = [true] := by
    rw [← List.map_singleton]
    constructor
    · intro h
      exact (List.map_injective_iff.mpr eBit.injective) h
    · intro h
      exact congrArg (List.map eBit) h
  have haccept :
      decide ((tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).output.map eBit =
        [eBit true]) =
        decide ((tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) t).output = [true]) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact hmap
  rw [hstate, houtput]
  rw [haccept]

/-- The lift: if a polynomial-time `F` decides `x[j]? = b` from `((j, b), w)` for all `j ≤ |x|`
and all `b`, then `KT(x) ≤ |w| + c (|w| + size |x| + 1)^d`. -/
theorem exists_KT_le_of_computableInPolyTime
    {F : (ℕ × Option Bool) × List Bool → Bool}
    (hF : ComputableInPolyTime F encRAInput encBool) :
    ∃ c d : ℕ, ∀ w x : List Bool,
      (∀ j ≤ x.length, ∀ b : Option Bool, F ((j, b), w) = decide (x[j]? = b)) →
        KT x ≤ ((w.length + c * (w.length + Nat.size x.length + 1) ^ d : ℕ) : ℕ∞) := by
  obtain ⟨T, S, hT, -, htm⟩ := hF
  obtain ⟨k, State, hfin, tm, htm⟩ := htm
  obtain ⟨D, C, hDC⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hT
  let : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let e : ℕ := 2 * (eRADesc (compiledRA eS tm)).length + 1
  refine ⟨e + 7 ^ D + C, D, ?_⟩
  intro w x hcorrect
  let m : ℕ := w.length + Nat.size x.length + 1
  let n₀ : ℕ := 4 * Nat.size x.length + 7 + w.length
  let τ : ℕ := n₀ ^ D + C
  let p : List Bool := compiledProg eS tm w
  have hpLen : p.length = e + w.length := by
    simp [p, e, compiledProg, Cslib.Encoding.length_delimit]
  have hm : 1 ≤ m := by
    dsimp [m]
    omega
  have hn₀ : n₀ ≤ 7 * m := by
    dsimp [m, n₀]
    omega
  have hpoly : τ ≤ 7 ^ D * m ^ D + C := by
    dsimp [τ]
    calc
      n₀ ^ D + C ≤ (7 * m) ^ D + C :=
        Nat.add_le_add_right (Nat.pow_le_pow_left hn₀ D) C
      _ = 7 ^ D * m ^ D + C := by rw [Nat.mul_pow]
  have hmPow : 1 ≤ m ^ D := by
    have hmPos : 0 < m := by omega
    have : 0 < m ^ D := by positivity
    omega
  have hePow : e ≤ e * m ^ D := by
    simpa using Nat.mul_le_mul_left e hmPow
  have hCPow : C ≤ C * m ^ D := by
    simpa using Nat.mul_le_mul_left C hmPow
  have hcoeff : e + (7 ^ D * m ^ D + C) ≤ (e + 7 ^ D + C) * m ^ D := by
    nlinarith
  have hinputBound (j : ℕ) (b : Option Bool) (hj : j ≤ x.length) :
      (encRAInput ((j, b), w)).length ≤ n₀ := by
    calc
      (encRAInput ((j, b), w)).length ≤ 4 * Nat.size j + 7 + w.length := by
        cases b <;> simp [encRAInput, encProd, encNat_apply, Nat.size_eq_bits_len,
          encBits_apply, encSilentOption, encBool_apply] <;> omega
      _ ≤ n₀ := by
        dsimp [n₀]
        have hsize := Nat.size_le_size hj
        omega
  have hgood : RAGood ∅ [] p x τ := by
    intro j hj b
    have hin := hinputBound j b hj
    have hTτ : T (encRAInput ((j, b), w)).length ≤ τ := by
      dsimp [τ]
      exact (hDC _).trans (Nat.add_le_add_right (Nat.pow_le_pow_left hin D) C)
    have hrun := (htm ((j, b), w)).runFrom_of_le hTτ
    have hhalt : (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) τ).state = none :=
      hrun.1
    have hout :
        (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) τ).output =
          [F ((j, b), w)] := by
      simpa only [encBool_apply] using hrun.2
    have hhalt' :
        (tm.runFrom (tm.initCfg (encRAInput ((j, b), w))) τ).state.isNone = true := by
      rw [hhalt]
      rfl
    rw [raAccept_compiledProg, hhalt']
    simp only [ite_true]
    rw [hout, hcorrect j hj b]
    simp
  have hKT : KT x ≤ ((p.length + τ : ℕ) : ℕ∞) := by
    have h := (KTWith_le_natCast_iff (A := ∅) (y := []) (x := x)
      (k := p.length + τ)).2 ⟨p, τ, hgood, le_rfl⟩
    simpa only [KT] using h
  have hnat : p.length + τ ≤ w.length + (e + 7 ^ D + C) * m ^ D := by
    rw [hpLen]
    calc
      (e + w.length) + τ ≤ (e + w.length) + (7 ^ D * m ^ D + C) :=
        Nat.add_le_add_left hpoly _
      _ = w.length + (e + (7 ^ D * m ^ D + C)) := by omega
      _ ≤ w.length + (e + 7 ^ D + C) * m ^ D := Nat.add_le_add_left hcoeff _
  exact hKT.trans (by exact_mod_cast hnat)

/-- The universal machine writes at most one output bit per step. -/
theorem length_le_of_universalTMRunFor_eq_some {p x : List Bool} {t : ℕ}
    (h : DescriptionMethod.universalTMRunFor p t = some x) : x.length ≤ t := by
  obtain ⟨out, hsim, rfl⟩ := DescriptionMethod.mem_universalTMRunFor_iff.mp h
  have hlen := (inv_iterate (decodeDesc (Cslib.Encoding.undelimit p))
    ((Cslib.Encoding.dropDelimited p).map eBit) t).2.1
  simp only [simulate, Prod.mk.injEq] at hsim
  rw [List.length_map, ← hsim.1]
  exact hlen

/-- `KT(x) ≤ k + c (k + t + 1)^d` whenever `K^t(x) ≤ k`. -/
theorem exists_KT_le_timeBoundedAt :
    ∃ c d : ℕ, ∀ (t : ℕ) (x : List Bool) (k : ℕ), timeBoundedAt t x ≤ k →
      KT x ≤ ((k + c * (k + t + 1) ^ d : ℕ) : ℕ∞) := by
  let dec : List Bool → ℕ × List Bool :=
    (Decoder.pair Decoder.unary Decoder.bits).decode
  let f : (ℕ × Option Bool) × List Bool → Bool := fun z =>
    (DescriptionMethod.universalTMRunFor (dec z.2).2 (dec z.2).1).elim false
      fun x' => decide (x'[min x'.length z.1.1]? = z.1.2)
  have hdec : ComputableInPolyTime dec encBits (encProd encUnary encBits) :=
    (Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime
  have htime : ComputableInPolyTime (fun z : (ℕ × Option Bool) × List Bool =>
      (dec z.2).1) encRAInput encUnary := by
    exact (ComputableInPolyTime.fst encUnary encBits).comp
      (hdec.comp (ComputableInPolyTime.snd _ _))
  have hprog : ComputableInPolyTime (fun z : (ℕ × Option Bool) × List Bool =>
      (dec z.2).2) encRAInput encBits := by
    exact (ComputableInPolyTime.snd encUnary encBits).comp
      (hdec.comp (ComputableInPolyTime.snd _ _))
  have hrun : ComputableInPolyTime (fun z : (ℕ × Option Bool) × List Bool =>
      DescriptionMethod.universalTMRunFor (dec z.2).2 (dec z.2).1)
      encRAInput (encSilentOption encBits) := by
    have hpair : ComputableInPolyTime
        (fun z : (ℕ × Option Bool) × List Bool => ((dec z.2).2, (dec z.2).1))
        encRAInput (encProd encBits encUnary) := hprog.prod htime
    simpa only [Function.comp_def] using
      (DescriptionMethod.computableInPolyTime_universalTMRunFor.comp hpair)
  have hbody : ComputableInPolyTime
      (fun p : ((ℕ × Option Bool) × List Bool) × List Bool =>
        decide (p.2[min p.2.length p.1.1.1]? = p.1.1.2))
      (encProd encRAInput encBits) encBool := by
    have hlist : ComputableInPolyTime (fun p : ((ℕ × Option Bool) × List Bool) × List Bool => p.2)
        (encProd encRAInput encBits) encBits := ComputableInPolyTime.snd _ _
    have hlen : ComputableInPolyTime (fun p : ((ℕ × Option Bool) × List Bool) × List Bool =>
        p.2.length) (encProd encRAInput encBits) encUnary :=
      (ComputableInPolyTime.length encBool).comp hlist
    have hindex : ComputableInPolyTime
        (fun p : ((ℕ × Option Bool) × List Bool) × List Bool => p.1.1.1)
        (encProd encRAInput encBits) encNat := by
      fun_prop
    have hcap : ComputableInPolyTime
        (fun p : ((ℕ × Option Bool) × List Bool) × List Bool =>
          min p.2.length p.1.1.1) (encProd encRAInput encBits) encUnary :=
      ComputableInPolyTime.binary_min_unary' hlen hindex
    have hget : ComputableInPolyTime
        (fun p : ((ℕ × Option Bool) × List Bool) × List Bool =>
          p.2[min p.2.length p.1.1.1]?)
        (encProd encRAInput encBits) (encSilentOption encBool) :=
      ComputableInPolyTime.bitsGetElem? hlist hcap
    have hquery : ComputableInPolyTime
        (fun p : ((ℕ × Option Bool) × List Bool) × List Bool => p.1.1.2)
        (encProd encRAInput encBits) (encSilentOption encBool) := by
      fun_prop
    exact ComputableInPolyTime.decide_eq' hget hquery
  have hF : ComputableInPolyTime f encRAInput encBool := by
    exact hrun.optionElimWithInput (fallback := fun _ => false)
      (ComputableInPolyTime.const false) hbody
  obtain ⟨c₀, d₀, hKT⟩ := exists_KT_le_of_computableInPolyTime hF
  refine ⟨c₀ * 3 ^ d₀ + 2, max d₀ 1, ?_⟩
  intro t x k hbound
  rw [timeBoundedAt_le_natCast_iff] at hbound
  obtain ⟨q, hq, hqx⟩ := hbound
  have hrunq : DescriptionMethod.universalTMRunFor q t = some x :=
    Option.mem_def.mp (by simpa only [DescriptionMethod.universalTM_runFor] using hqx)
  let w := encProd encUnary encBits (t, q)
  have hdecode : dec w = (t, q) :=
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc (t, q)
  have hcorrect : ∀ j ≤ x.length, ∀ b : Option Bool,
      f ((j, b), w) = decide (x[j]? = b) := by
    intro j hj b
    simp only [f, hdecode, hrunq, Option.elim_some]
    have hlookup : x[min x.length j]? = x[j]? := by
      by_cases hjx : j < x.length
      · simp [Nat.min_eq_right hjx.le]
      · simp [Nat.min_eq_left (Nat.le_of_not_lt hjx),
          List.getElem?_eq_none (Nat.le_of_not_lt hjx)]
    rw [hlookup]
  have hKTx := hKT w x hcorrect
  have hlenx : x.length ≤ t := length_le_of_universalTMRunFor_eq_some hrunq
  have hsizex : Nat.size x.length ≤ t := (Nat.size_le_self _).trans hlenx
  have hwlen : w.length ≤ k + 2 * t + 1 := by
    dsimp [w]
    simp only [List.length_append, length_delimit, List.length_replicate]
    omega
  let m := k + t + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have harg : w.length + Nat.size x.length + 1 ≤ 3 * m := by
    dsimp [m]
    omega
  have hword : w.length ≤ 2 * m := by
    dsimp [m]
    omega
  have hd : d₀ ≤ max d₀ 1 := le_max_left _ _
  have hone : 1 ≤ max d₀ 1 := le_max_right _ _
  have hpow : m ≤ m ^ max d₀ 1 := by
    calc
      m = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ max d₀ 1 := Nat.pow_le_pow_right hm hone
  have hpow₀ : m ^ d₀ ≤ m ^ max d₀ 1 := Nat.pow_le_pow_right hm hd
  have hpoly : w.length + c₀ * (w.length + Nat.size x.length + 1) ^ d₀ ≤
      (c₀ * 3 ^ d₀ + 2) * m ^ max d₀ 1 := by
    have hargpow : (w.length + Nat.size x.length + 1) ^ d₀ ≤ (3 * m) ^ d₀ :=
      Nat.pow_le_pow_left harg d₀
    have h3pow : (3 * m) ^ d₀ = 3 ^ d₀ * m ^ d₀ := Nat.mul_pow 3 m d₀
    have hterm₁ : c₀ * (w.length + Nat.size x.length + 1) ^ d₀ ≤
        c₀ * 3 ^ d₀ * m ^ max d₀ 1 := by
      calc
        c₀ * (w.length + Nat.size x.length + 1) ^ d₀ ≤ c₀ * (3 * m) ^ d₀ :=
          Nat.mul_le_mul_left c₀ hargpow
        _ = c₀ * (3 ^ d₀ * m ^ d₀) := by rw [h3pow]
        _ ≤ c₀ * (3 ^ d₀ * m ^ max d₀ 1) := by
          exact Nat.mul_le_mul_left c₀ (Nat.mul_le_mul_left _ hpow₀)
        _ = c₀ * 3 ^ d₀ * m ^ max d₀ 1 := by ring
    have hterm₂ : w.length ≤ 2 * m ^ max d₀ 1 :=
      hword.trans (Nat.mul_le_mul_left 2 hpow)
    rw [Nat.add_mul]
    omega
  calc
    KT x ≤ ((w.length + c₀ * (w.length + Nat.size x.length + 1) ^ d₀ : ℕ) : ℕ∞) := hKTx
    _ ≤ ((k + (c₀ * 3 ^ d₀ + 2) * m ^ max d₀ 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (hpoly.trans (Nat.le_add_left _ k))

/-- `KT(x) ≤ c · 2^{d k}` whenever `Kt(x) ≤ k`. -/
theorem exists_KT_le_two_pow_levinKt :
    ∃ c d : ℕ, ∀ (x : List Bool) (k : ℕ), levinKt x ≤ k →
      KT x ≤ ((c * 2 ^ (d * k) : ℕ) : ℕ∞) := by
  obtain ⟨c₀, d₀, htime⟩ := exists_KT_le_timeBoundedAt
  refine ⟨1 + c₀ * 3 ^ d₀, max d₀ 1, ?_⟩
  intro x k hk
  obtain ⟨p, s, hrun, hcost⟩ := levinKt_le_natCast_iff.mp hk
  have hslog : Nat.clog 2 s ≤ k := by omega
  have hs : s ≤ 2 ^ k := by
    calc
      s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide : 1 < 2) s
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hslog
  have hrun' : x ∈ (DescriptionMethod.universalTM.run p).runFor (2 ^ k) :=
    Computation.mem_runFor_of_le hs hrun
  have htimeBound : timeBoundedAt (2 ^ k) x ≤ k :=
    timeBoundedAt_le_natCast_iff.mpr ⟨p, by omega, hrun'⟩
  have hKT := htime (2 ^ k) x k htimeBound
  have hbase : k + 2 ^ k + 1 ≤ 3 * 2 ^ k := by
    have hpow := Nat.lt_two_pow_self (n := k)
    omega
  have hpow : (k + 2 ^ k + 1) ^ d₀ ≤ 3 ^ d₀ * 2 ^ (d₀ * k) := by
    calc
      (k + 2 ^ k + 1) ^ d₀ ≤ (3 * 2 ^ k) ^ d₀ := Nat.pow_le_pow_left hbase _
      _ = 3 ^ d₀ * 2 ^ (k * d₀) := by rw [Nat.mul_pow, Nat.pow_mul]
      _ = 3 ^ d₀ * 2 ^ (d₀ * k) := by rw [Nat.mul_comm k d₀]
  have hexp : d₀ * k ≤ max d₀ 1 * k := Nat.mul_le_mul_right k (le_max_left d₀ 1)
  have hbigexp : k ≤ max d₀ 1 * k := by
    calc
      k = 1 * k := by simp
      _ ≤ max d₀ 1 * k := Nat.mul_le_mul_right k (le_max_right d₀ 1)
  have hbound : k + c₀ * (k + 2 ^ k + 1) ^ d₀ ≤
      (1 + c₀ * 3 ^ d₀) * 2 ^ (max d₀ 1 * k) := by
    calc
      k + c₀ * (k + 2 ^ k + 1) ^ d₀ ≤
          2 ^ k + c₀ * (3 ^ d₀ * 2 ^ (d₀ * k)) :=
        Nat.add_le_add (Nat.lt_two_pow_self.le) (Nat.mul_le_mul_left c₀ hpow)
      _ ≤ 2 ^ (max d₀ 1 * k) + c₀ * (3 ^ d₀ * 2 ^ (max d₀ 1 * k)) := by
        exact Nat.add_le_add
          (Nat.pow_le_pow_right (by decide : 0 < 2) hbigexp)
          (Nat.mul_le_mul_left c₀
            (Nat.mul_le_mul_left (3 ^ d₀)
              (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)))
      _ = (1 + c₀ * 3 ^ d₀) * 2 ^ (max d₀ 1 * k) := by
        rw [Nat.add_mul, one_mul, ← Nat.mul_assoc]
  exact hKT.trans (by exact_mod_cast hbound)

/-- The state of the printer: the program and clock `(p, t)`, the current index `j` and the bits
printed so far. -/
abbrev PrinterState : Type := (List Bool × ℕ) × (ℕ × List Bool)

/-- The encoding of printer states; `none` is the halted state. -/
abbrev ePrinterState : Option PrinterState ↪ List Bool :=
  encSilentOption (encProd (encProd encBits encUnary) (encProd encNat encBits))

/-- The printer stops at index `j` if `j ≥ 2 ^ (t + 1)` or the program answers that position
`j` holds the end marker. -/
noncomputable def printerHalts (p : List Bool) (t j : ℕ) : Bool :=
  decide (t + 1 < Nat.size j) || decide (raAccept ∅ [] p j none t = some true)

/-- The bit printed at index `j`: whether the program answers that position `j` holds `true`. -/
noncomputable def printerBit (p : List Bool) (t j : ℕ) : Bool :=
  decide (raAccept ∅ [] p j (some true) t = some true)

/-- One round of the printer: halt, or print the bit at the current index and move on. -/
noncomputable def printerStep : Option PrinterState → Option PrinterState
  | none => none
  | some s =>
      if printerHalts s.1.1 s.1.2 s.2.1 then none
      else some (s.1, (s.2.1 + 1, s.2.2 ++ [printerBit s.1.1 s.1.2 s.2.1]))

/-- The initial printer state on `(p, t)`. -/
def printerInit (a : List Bool × ℕ) : Option PrinterState := some (a, (0, []))

/-- The word printed so far. -/
def printerFin : Option PrinterState → List Bool
  | none => []
  | some s => s.2.2

/-- One round of the printer is polynomial-time computable. -/
theorem computableInPolyTime_printerStep :
    ComputableInPolyTime printerStep ePrinterState ePrinterState := by
  let encS := encProd (encProd encBits encUnary) (encProd encNat encBits)
  have ht : ComputableInPolyTime
      (fun s : PrinterState => s.1.2) encS encUnary := by
    fun_prop
  have hj : ComputableInPolyTime
      (fun s : PrinterState => s.2.1) encS encNat := by
    fun_prop
  have hout : ComputableInPolyTime
      (fun s : PrinterState => s.2.2) encS encBits := by
    fun_prop
  have hargs (b : Option Bool) :
      ComputableInPolyTime
        (fun s : PrinterState =>
          (([] : List Bool), (s.1.1, ((s.2.1, b), s.1.2)))) encS
        (encProd encBits (encProd encBits
          (encProd (encProd encNat (encSilentOption encBool)) encUnary))) := by
    fun_prop
  have hend : ComputableInPolyTime
      (fun s : PrinterState =>
        decide (raAccept ∅ [] s.1.1 s.2.1 none s.1.2 = some true)) encS encBool := by
    have hacc := computableInPolyTime_raAccept.comp (hargs none)
    exact hacc.decide_eq' (ComputableInPolyTime.const (some true))
  have hbit : ComputableInPolyTime
      (fun s : PrinterState => printerBit s.1.1 s.1.2 s.2.1) encS encBool := by
    unfold printerBit
    have hacc := computableInPolyTime_raAccept.comp (hargs (some true))
    exact hacc.decide_eq' (ComputableInPolyTime.const (some true))
  have htSucc : ComputableInPolyTime
      (fun s : PrinterState => s.1.2 + 1) encS encUnary :=
    ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)
  have hsize : ComputableInPolyTime
      (fun s : PrinterState => Nat.size s.2.1) encS encUnary :=
    ComputableInPolyTime.binary_size.comp hj
  have hcap : ComputableInPolyTime
      (fun s : PrinterState => decide (s.1.2 + 1 < Nat.size s.2.1)) encS encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp htSucc)
      (ComputableInPolyTime.unary_to_binary.comp hsize)
  have hhalts : ComputableInPolyTime
      (fun s : PrinterState => printerHalts s.1.1 s.1.2 s.2.1) encS encBool := by
    simpa [printerHalts] using ComputableInPolyTime.bool_or' hcap hend
  have hsucc : ComputableInPolyTime
      (fun s : PrinterState => s.2.1 + 1) encS encNat :=
    ComputableInPolyTime.binary_add' hj (ComputableInPolyTime.const 1)
  have hout' : ComputableInPolyTime
      (fun s : PrinterState =>
        s.2.2 ++ [printerBit s.1.1 s.1.2 s.2.1]) encS encBits := by
    have hbitList' := ComputableInPolyTime.bitsCons hbit
      (ComputableInPolyTime.const (encIn := encS) (encOut := encBits) ([] : List Bool))
    simpa using ComputableInPolyTime.bitsAppend hout hbitList'
  have hparams : ComputableInPolyTime
      (fun s : PrinterState => s.1) encS (encProd encBits encUnary) := by
    fun_prop
  have hfields : ComputableInPolyTime
      (fun s : PrinterState =>
        (s.2.1 + 1, s.2.2 ++ [printerBit s.1.1 s.1.2 s.2.1])) encS
      (encProd encNat encBits) := hsucc.prod hout'
  have hnext : ComputableInPolyTime
      (fun s : PrinterState =>
        (s.1, (s.2.1 + 1, s.2.2 ++ [printerBit s.1.1 s.1.2 s.2.1]))) encS encS :=
    hparams.prod hfields
  have hsome : ComputableInPolyTime
      (fun s : PrinterState => some
        (s.1, (s.2.1 + 1, s.2.2 ++ [printerBit s.1.1 s.1.2 s.2.1]))) encS
      (encSilentOption encS) := ComputableInPolyTime.optionSome encS |>.comp hnext
  have hnone : ComputableInPolyTime
      (fun _ : PrinterState => (none : Option PrinterState)) encS
      (encSilentOption encS) := ComputableInPolyTime.const none
  have hbody : ComputableInPolyTime
      (fun s : PrinterState =>
        if printerHalts s.1.1 s.1.2 s.2.1 then none else
          some (s.1, (s.2.1 + 1,
            s.2.2 ++ [printerBit s.1.1 s.1.2 s.2.1]))) encS
      (encSilentOption encS) :=
    ComputableInPolyTime.ite' hhalts hnone hsome
  have hbody' : ComputableInPolyTime
      (fun z : Option PrinterState × PrinterState =>
        if printerHalts z.2.1.1 z.2.1.2 z.2.2.1 then none else
          some (z.2.1, (z.2.2.1 + 1,
            z.2.2.2 ++ [printerBit z.2.1.1 z.2.1.2 z.2.2.1])))
      (encProd (encSilentOption encS) encS) (encSilentOption encS) := by
    exact hbody.comp (ComputableInPolyTime.snd _ _)
  have hstep : ComputableInPolyTime
      (fun o : Option PrinterState =>
        o.elim none (fun s =>
          if printerHalts s.1.1 s.1.2 s.2.1 then none else
            some (s.1, (s.2.1 + 1,
              s.2.2 ++ [printerBit s.1.1 s.1.2 s.2.1]))))
      (encSilentOption encS) (encSilentOption encS) := by
    exact ComputableInPolyTime.optionElimWithInput
      (value := fun o : Option PrinterState => o)
      (fallback := fun _ : Option PrinterState => none)
      (body := fun _ s =>
        if printerHalts s.1.1 s.1.2 s.2.1 then none else
          some (s.1, (s.2.1 + 1,
            s.2.2 ++ [printerBit s.1.1 s.1.2 s.2.1])))
      ComputableInPolyTime.id' (ComputableInPolyTime.const none) hbody'
  refine hstep.of_enc_eq ?_
  intro o
  cases o <;> rfl

/-- The initial printer state is polynomial-time computable. -/
theorem computableInPolyTime_printerInit :
    ComputableInPolyTime printerInit (encProd encBits encUnary) ePrinterState := by
  change ComputableInPolyTime (fun a : List Bool × ℕ => some (a, (0, [])))
    (encProd encBits encUnary)
    (encSilentOption
      (encProd (encProd encBits encUnary) (encProd encNat encBits)))
  have hpair :
      ComputableInPolyTime (fun a : List Bool × ℕ => (a, (0, [])))
        (encProd encBits encUnary)
        (encProd (encProd encBits encUnary) (encProd encNat encBits)) := by
    exact (ComputableInPolyTime.id' (encIn := encProd encBits encUnary)).prod
      (ComputableInPolyTime.const (encIn := encProd encBits encUnary)
        (encOut := encProd encNat encBits) (0, []))
  exact (ComputableInPolyTime.optionSome
    (enc := encProd (encProd encBits encUnary) (encProd encNat encBits))).comp hpair

/-- Reading out the printed word is polynomial-time computable. -/
theorem computableInPolyTime_printerFin :
    ComputableInPolyTime printerFin ePrinterState encBits := by
  let encState := encProd (encProd encBits encUnary) (encProd encNat encBits)
  have hvalue : ComputableInPolyTime (fun o : Option PrinterState => o)
      ePrinterState (encSilentOption encState) := ComputableInPolyTime.id'
  have hfallback : ComputableInPolyTime
      (fun _ : Option PrinterState => ([] : List Bool)) ePrinterState encBits :=
    ComputableInPolyTime.const []
  have houtput : ComputableInPolyTime (fun s : PrinterState => s.2.2)
      encState encBits :=
    (ComputableInPolyTime.snd encNat encBits).comp
      (ComputableInPolyTime.snd (encProd encBits encUnary) (encProd encNat encBits))
  have hbody : ComputableInPolyTime
      (fun p : Option PrinterState × PrinterState => p.2.2.2)
      (encProd ePrinterState encState) encBits :=
    houtput.comp (ComputableInPolyTime.snd ePrinterState encState)
  have h := ComputableInPolyTime.optionElimWithInput
    (value := fun o : Option PrinterState => o)
    (fallback := fun _ : Option PrinterState => ([] : List Bool))
    (body := fun _ s => s.2.2) hvalue hfallback hbody
  exact h.of_enc_eq fun o => by cases o <;> rfl

/-- The printer always stops at index `2 ^ (t + 1)`. -/
theorem printerHalts_two_pow (p : List Bool) (t : ℕ) :
    printerHalts p t (2 ^ (t + 1)) = true := by
  simp [printerHalts, Nat.size_pow]

/-- The first index at which the printer stops. -/
noncomputable def printerStop (a : List Bool × ℕ) : ℕ :=
  Nat.find (⟨2 ^ (a.2 + 1), printerHalts_two_pow a.1 a.2⟩ :
    ∃ j, printerHalts a.1 a.2 j = true)

/-- Up to its stopping index, the printer has printed the bits at indices `0, …, n - 1`. -/
theorem printerStep_iterate (a : List Bool × ℕ) {n : ℕ} (hn : n ≤ printerStop a) :
    printerStep^[n] (printerInit a) =
      some (a, (n, (List.range n).map (printerBit a.1 a.2))) := by
  induction n with
  | zero =>
      simp [printerInit]
  | succ n ih =>
      have hn' : n ≤ printerStop a := by omega
      have hlt : n < printerStop a := by omega
      have hhalt : printerHalts a.1 a.2 n = false := by
        cases hb : printerHalts a.1 a.2 n with
        | false => rfl
        | true =>
            have hmin : ¬ printerHalts a.1 a.2 n = true := by
              exact Nat.find_min
                (show ∃ j, printerHalts a.1 a.2 j = true from
                  ⟨2 ^ (a.2 + 1), printerHalts_two_pow a.1 a.2⟩)
                (by simpa [printerStop] using hlt)
            exact (hmin hb).elim
      rw [Function.iterate_succ_apply', ih hn']
      simp [printerStep, hhalt, List.range_succ]

/-- One round after its stopping index, the printer has halted. -/
theorem printerStep_iterate_stop (a : List Bool × ℕ) :
    printerStep^[printerStop a + 1] (printerInit a) = none := by
  have hhalts : printerHalts a.1 a.2 (printerStop a) = true := by
    exact Nat.find_spec
      (⟨2 ^ (a.2 + 1), printerHalts_two_pow a.1 a.2⟩ :
        ∃ j, printerHalts a.1 a.2 j = true)
  rw [Function.iterate_succ_apply', printerStep_iterate a le_rfl]
  simp [printerStep, hhalts]

/-- On a program describing `x` within `t` steps, the printer stops at index `|x|` and has
printed `x`. -/
theorem printer_eq_of_raGood {p x : List Bool} {t : ℕ} (h : RAGood ∅ [] p x t) :
    printerStop (p, t) = x.length ∧
      printerFin (printerStep^[x.length] (printerInit (p, t))) = x := by
  have hlen : x.length < 2 ^ (t + 1) := length_lt_two_pow_of_raGood h
  have hhaltsBefore (j : ℕ) (hj : j < x.length) : printerHalts p t j = false := by
    have hjpow : j < 2 ^ (t + 1) := hj.trans hlen
    have hsize : Nat.size j ≤ t + 1 := Nat.size_le.mpr hjpow
    have hquery := h j (Nat.le_of_lt hj) none
    have hanswer : raAccept ∅ [] p j none t = some false := by
      simpa [List.getElem?_eq_getElem hj] using hquery
    simp [printerHalts, hsize, hanswer]
  have hhaltAt : printerHalts p t x.length = true := by
    have hquery := h x.length le_rfl none
    have hanswer : raAccept ∅ [] p x.length none t = some true := by
      simpa using hquery
    simp [printerHalts, hanswer]
  have hstop : printerStop (p, t) = x.length := by
    unfold printerStop
    apply (Nat.find_eq_iff _).2
    refine ⟨hhaltAt, ?_⟩
    intro j hj
    simp [hhaltsBefore j hj]
  have hbit (j : ℕ) (hj : j < x.length) : printerBit p t j = x[j] := by
    have hquery := h j (Nat.le_of_lt hj) (some true)
    simp [printerBit, hquery, List.getElem?_eq_getElem hj]
  have hprinted : (List.range x.length).map (printerBit p t) = x := by
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      simp only [List.getElem_map, List.getElem_range]
      exact hbit j hj₂
  refine ⟨hstop, ?_⟩
  rw [printerStep_iterate (p, t) (n := x.length) (by rw [hstop])]
  simpa [printerFin] using hprinted

/-- The printer loop has a time and space certificate polynomial in its input length and
stopping index. -/
private theorem exists_computableInO_printerLoop :
    ∃ _c d : ℕ, ComputableInOWithOutput
      (fun a : List Bool × ℕ =>
        printerFin (printerStep^[printerStop a] (printerInit a)))
      (encProd encBits encUnary) encBits
      (fun a => (printerStop a + 1) *
        (4 * a.1.length + 2 * a.2 + 3 * printerStop a + 5 +
          (encProd encBits encUnary a).length + 1) ^ d)
      (fun a =>
        (4 * a.1.length + 2 * a.2 + 3 * printerStop a + 5 +
          (encProd encBits encUnary a).length + 1) ^ (d + 1)) := by
  let r : (List Bool × ℕ) → ℕ := printerStop
  let l : (List Bool × ℕ) → ℕ := fun a =>
    4 * a.1.length + 2 * a.2 + 3 * r a + 5
  let N : (List Bool × ℕ) → ℕ := fun a => l a + (encProd encBits encUnary a).length + 1
  have hl : ∀ a, ∀ n ≤ r a,
      (ePrinterState (printerStep^[n] (printerInit a))).length ≤ l a := by
    intro a n hn
    rw [printerStep_iterate a hn]
    simp only [ePrinterState, encSilentOption_some, List.length_cons, length_encProd,
      encBits_apply, encUnary_apply, List.length_replicate, encNat_apply,
      Nat.size_eq_bits_len, List.length_map, List.length_range]
    have hnsize : Nat.size n ≤ n := Nat.size_le_self n
    dsimp [l, r] at hn ⊢
    omega
  have hne : ∀ a, ∀ n < r a,
      ePrinterState (printerStep^[n + 1] (printerInit a)) ≠ [] := by
    intro a n hn
    have hn' : n + 1 ≤ r a := Nat.succ_le_of_lt hn
    rw [printerStep_iterate a hn']
    simp [ePrinterState, encSilentOption_some]
  have hnil : ∀ a,
      ePrinterState (printerStep^[r a + 1] (printerInit a)) = [] := by
    intro a
    rw [printerStep_iterate_stop a]
    simp [ePrinterState, encSilentOption_none]
  obtain ⟨c₀, d₀, hraw⟩ :=
    Turing.MultiTapeTM.exists_computableInTimeAndSpace_iterateWhile
      (encIn := encProd encBits encUnary) (encState := ePrinterState) (encOut := encBits)
      computableInPolyTime_printerInit computableInPolyTime_printerStep
      computableInPolyTime_printerFin (r := r) (l := l) hl hne hnil
  have hNpos (a : List Bool × ℕ) : 1 ≤ N a := by
    dsimp [N, l, r]
    omega
  have hNle (a : List Bool × ℕ) : r a ≤ N a ^ (d₀ + 1) := by
    have hpow : N a ≤ N a ^ (d₀ + 1) := by
      calc
        N a = N a ^ 1 := (Nat.pow_one _).symm
        _ ≤ N a ^ (d₀ + 1) := Nat.pow_le_pow_right (hNpos a) (by omega)
    have hle : r a ≤ N a := by dsimp [N, l]; omega
    exact hle.trans hpow
  have htime :
      (fun a : List Bool × ℕ => c₀ * (r a + 1) * N a ^ d₀) ≼
        (fun a => (r a + 1) * N a ^ d₀) := by
    refine ⟨c₀, fun a => ?_⟩
    simp only [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c₀ (Nat.le_add_right _ _)
  have hspace :
      (fun a : List Bool × ℕ => c₀ * N a ^ d₀) ≼
        (fun a => N a ^ (d₀ + 1)) := by
    refine ⟨c₀, fun a => ?_⟩
    have hpow : N a ^ d₀ ≤ N a ^ (d₀ + 1) :=
      Nat.pow_le_pow_right (hNpos a) (by omega)
    exact (Nat.mul_le_mul_left c₀ hpow).trans
      (Nat.mul_le_mul_left c₀ (Nat.le_add_right _ _))
  have hBigO : ComputableInO
      (fun a : List Bool × ℕ => printerFin (printerStep^[r a] (printerInit a)))
      (encProd encBits encUnary) encBits
      (fun a => (r a + 1) * N a ^ d₀) (fun a => N a ^ (d₀ + 1)) :=
    ComputableInO.of_bounds hraw htime hspace
  have houtput :
      (fun a : List Bool × ℕ =>
        (encBits (printerFin (printerStep^[r a] (printerInit a)))).length) ≼
          (fun a => N a ^ (d₀ + 1)) := by
    refine ⟨1, fun a => ?_⟩
    have htraj := printerStep_iterate a (Nat.le_refl (r a))
    change (encBits (printerFin (printerStep^[r a] (printerInit a)))).length ≤
      1 * (N a ^ (d₀ + 1) + 1)
    rw [htraj]
    simp only [printerFin, encBits_apply, List.length_map, List.length_range, one_mul]
    exact (hNle a).trans (Nat.le_add_right _ _)
  have hO := hBigO.with_output_bound houtput
  refine ⟨c₀ + 1, d₀, ?_⟩
  simpa only [r, l, N, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hO

/-- Every random-access description of `x` yields a time-bounded ordinary description with
polynomial clock in `|p| + t + |x|` and description length at most `|p| + t + c`. -/
private theorem exists_timeBoundedAt_le_KT_of_printerLoop
    (hloop : ∃ _c d : ℕ, ComputableInOWithOutput
      (fun a : List Bool × ℕ =>
        printerFin (printerStep^[printerStop a] (printerInit a)))
      (encProd encBits encUnary) encBits
      (fun a => (printerStop a + 1) *
        (4 * a.1.length + 2 * a.2 + 3 * printerStop a + 5 +
          (encProd encBits encUnary a).length + 1) ^ d)
      (fun a =>
        (4 * a.1.length + 2 * a.2 + 3 * printerStop a + 5 +
          (encProd encBits encUnary a).length + 1) ^ (d + 1))) :
    ∃ c d : ℕ, ∀ (p : List Bool) (t : ℕ) (x : List Bool),
      RAGood ∅ [] p x t →
        timeBoundedAt (c * (p.length + t + x.length + 1) ^ d) x ≤
          ((p.length + t + c : ℕ) : ℕ∞) := by
  obtain ⟨c₀, d₀, hloop⟩ := hloop
  let swapUnary : ℕ × List Bool → List Bool × ℕ := fun a => (a.2, a.1)
  have hswap : ComputableInOWithOutput swapUnary (encProd encNat encBits) (encProd encBits encUnary)
      (fun a => 2 * (encProd encNat encBits a).length + a.1)
      (fun a => 2 * (encProd encNat encBits a).length + a.1) := by
    have h := (ComputableInOWithOutput.snd encNat encBits).prod
      (ComputableInOWithOutput.natToUnary.comp (ComputableInOWithOutput.fst encNat encBits))
    change ComputableInOWithOutput (fun a : ℕ × List Bool => (a.2, a.1)) _ _ _ _
    exact h.mono_le (fun a => by dsimp; omega) (fun a => by dsimp; omega)
  have hcomp : ComputableInOWithOutput
      (fun a : ℕ × List Bool =>
        printerFin (printerStep^[printerStop (a.2, a.1)] (printerInit (a.2, a.1))))
      (encProd encNat encBits) encBits
      (fun a => 2 * (encProd encNat encBits a).length + a.1 +
        (printerStop (a.2, a.1) + 1) *
          (4 * a.2.length + 2 * a.1 + 3 * printerStop (a.2, a.1) + 5 +
            (encProd encBits encUnary (a.2, a.1)).length + 1) ^ d₀)
      (fun a => 2 * (encProd encNat encBits a).length + a.1 +
        (4 * a.2.length + 2 * a.1 + 3 * printerStop (a.2, a.1) + 5 +
          (encProd encBits encUnary (a.2, a.1)).length + 1) ^ (d₀ + 1)) := by
    change ComputableInOWithOutput
      ((fun a : List Bool × ℕ =>
        printerFin (printerStep^[printerStop a] (printerInit a))) ∘ swapUnary)
      (encProd encNat encBits) encBits _ _
    exact hloop.comp hswap
  obtain ⟨c₂, ⟨k, State, hfin, tm, htm⟩, -⟩ := hcomp
  obtain ⟨c₃, hsim⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨max (c₃ + 3) (c₂ * (8 + 7 ^ d₀)), d₀ + 1, ?_⟩
  intro p t x hgood
  let a : ℕ × List Bool := (t, p)
  let m : ℕ := p.length + t + x.length + 1
  let loopN : ℕ := 4 * p.length + 2 * t + 3 * printerStop (p, t) + 5 +
    (encProd encBits encUnary (p, t)).length + 1
  let τ : ℕ := c₂ *
    (2 * (encProd encNat encBits (t, p)).length + t +
      (printerStop (p, t) + 1) * loopN ^ d₀ + 1)
  have hprint := printer_eq_of_raGood hgood
  have hout :
      (fun a : ℕ × List Bool =>
        printerFin (printerStep^[printerStop (a.2, a.1)] (printerInit (a.2, a.1)))) a = x := by
    change printerFin (printerStep^[printerStop (p, t)] (printerInit (p, t))) = x
    rw [hprint.1]
    exact hprint.2
  have hcomputes : tm.Computes (encProd encNat encBits (t, p)) x := by
    simpa [a, swapUnary, Function.comp_apply, encBits_apply, hout] using (htm a).1
  have hruns : tm.RunsInTime (encProd encNat encBits (t, p)) τ := by
    simpa [τ, a, swapUnary, Function.comp_apply, loopN] using (htm a).2.1
  have htmBound := DescriptionMethod.etimeBoundedComplexity_ofMultiTapeTM_le hruns hcomputes
  have hbinLen : (encProd encNat encBits (t, p)).length =
      2 * Nat.size t + 1 + p.length := by
    simp only [length_encProd, encNat_apply, Nat.size_eq_bits_len, encBits_apply]
  have hloopInputLen : (encProd encBits encUnary (p, t)).length = 2 * p.length + 1 + t := by
    simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
  have hsizet : 2 * Nat.size t ≤ t + 2 := by
    by_cases ht : t = 0
    · simp [ht]
    have hsize : 1 ≤ Nat.size t := by
      have hpos : 0 < t := Nat.pos_iff_ne_zero.mpr ht
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.size_pos.mpr hpos))
    have hpow : 2 ^ (Nat.size t - 1) ≤ t := by
      exact (Nat.lt_size).mp (Nat.sub_lt hsize (by decide))
    have hdouble : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst m
          norm_num
        have hmpos : 1 ≤ m := by omega
        have hih := ih hmpos
        have hpow2 : 2 ≤ 2 ^ m := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hmpos
        rw [Nat.pow_succ]
        nlinarith
    have hsmall : 2 * Nat.size t ≤ 2 ^ (Nat.size t - 1) + 2 := by
      by_cases hs : Nat.size t = 1
      · simp [hs]
      have hs' : 2 ≤ Nat.size t := by omega
      calc
        2 * Nat.size t = 2 * (Nat.size t - 1) + 2 := by omega
        _ ≤ 2 ^ (Nat.size t - 1) + 2 := by
          exact Nat.add_le_add_right
            (hdouble (Nat.size t - 1) (by omega)) 2
    omega
  have hinputLen : (encProd encNat encBits (t, p)).length ≤ p.length + t + 3 := by
    rw [hbinLen]
    omega
  have htimeUniversal :
      timeBoundedAt τ x ≤ ((p.length + t + 3 + c₃ : ℕ) : ℕ∞) := by
    calc
      timeBoundedAt τ x ≤ (DescriptionMethod.ofMultiTapeTM tm).etimeBoundedComplexity τ x + c₃ := by
        simpa [timeBoundedAt] using hsim τ x
      _ ≤ ((encProd encNat encBits (t, p)).length : ℕ∞) + c₃ :=
        by simpa only [add_comm] using add_le_add_left htmBound (c₃ : ℕ∞)
      _ = (( (encProd encNat encBits (t, p)).length + c₃ : ℕ) : ℕ∞) := by simp
      _ ≤ ((p.length + t + 3 + c₃ : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hinputLen c₃
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmpow : m ≤ m ^ (d₀ + 1) := by
    calc
      m = m ^ 1 := (Nat.pow_one _).symm
      _ ≤ m ^ (d₀ + 1) := Nat.pow_le_pow_right hm (by omega)
  have hinputClock : 2 * (encProd encNat encBits (t, p)).length + t ≤ 7 * m := by
    rw [hbinLen]
    dsimp [m]
    omega
  have hloopSize : loopN ≤ 7 * m := by
    change 4 * p.length + 2 * t + 3 * printerStop (p, t) + 5 +
      (encProd encBits encUnary (p, t)).length + 1 ≤ 7 * m
    rw [hprint.1, hloopInputLen]
    dsimp [m]
    omega
  have hstop : printerStop (p, t) + 1 ≤ m := by
    rw [hprint.1]
    dsimp [m]
    omega
  have hloopPow : loopN ^ d₀ ≤ (7 * m) ^ d₀ := Nat.pow_le_pow_left hloopSize d₀
  have hloopTerm : (printerStop (p, t) + 1) * loopN ^ d₀ ≤
      7 ^ d₀ * m ^ (d₀ + 1) := by
    calc
      (printerStop (p, t) + 1) * loopN ^ d₀ ≤ m * (7 * m) ^ d₀ :=
        Nat.mul_le_mul hstop hloopPow
      _ = 7 ^ d₀ * m ^ (d₀ + 1) := by
        rw [Nat.mul_pow]
        rw [Nat.pow_succ]
        ring
  have hclockSum : 2 * (encProd encNat encBits (t, p)).length + t +
      (printerStop (p, t) + 1) * loopN ^ d₀ + 1 ≤
        (8 + 7 ^ d₀) * m ^ (d₀ + 1) := by
    have hclock1 : 2 * (encProd encNat encBits (t, p)).length + t ≤
        7 * m ^ (d₀ + 1) :=
      hinputClock.trans (Nat.mul_le_mul_left 7 hmpow)
    calc
      _ ≤ 7 * m ^ (d₀ + 1) + 7 ^ d₀ * m ^ (d₀ + 1) + 1 := by
        exact Nat.add_le_add_right (Nat.add_le_add hclock1 hloopTerm) 1
      _ ≤ (8 + 7 ^ d₀) * m ^ (d₀ + 1) := by
        have hOne : 1 ≤ m ^ (d₀ + 1) := by omega
        nlinarith [show 7 * m ^ (d₀ + 1) + 7 ^ d₀ * m ^ (d₀ + 1) +
            m ^ (d₀ + 1) = (8 + 7 ^ d₀) * m ^ (d₀ + 1) by ring]
  have hτ : τ ≤ c₂ * (8 + 7 ^ d₀) * m ^ (d₀ + 1) := by
    dsimp [τ]
    calc
      c₂ * (2 * (encProd encNat encBits (t, p)).length + t +
          (printerStop (p, t) + 1) * loopN ^ d₀ + 1) ≤
        c₂ * ((8 + 7 ^ d₀) * m ^ (d₀ + 1)) := Nat.mul_le_mul_left c₂ hclockSum
      _ = c₂ * (8 + 7 ^ d₀) * m ^ (d₀ + 1) := by ring
  have hclockFinal : τ ≤ max (c₃ + 3) (c₂ * (8 + 7 ^ d₀)) * m ^ (d₀ + 1) :=
    hτ.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hcostFinal : p.length + t + 3 + c₃ ≤
      p.length + t + max (c₃ + 3) (c₂ * (8 + 7 ^ d₀)) := by omega
  calc
    timeBoundedAt
        (max (c₃ + 3) (c₂ * (8 + 7 ^ d₀)) * (p.length + t + x.length + 1) ^ (d₀ + 1)) x ≤
        timeBoundedAt τ x := by
          exact timeBoundedAt_anti (by simpa [m] using hclockFinal)
    _ ≤ ((p.length + t + 3 + c₃ : ℕ) : ℕ∞) := htimeUniversal
    _ ≤ ((p.length + t + max (c₃ + 3) (c₂ * (8 + 7 ^ d₀)) : ℕ) : ℕ∞) := by
      exact_mod_cast hcostFinal

/-- `K^{c (|x| + 1)^d}(x) ≤ KT(x) + c`. -/
theorem exists_timeBoundedAt_le_KT :
    ∃ c d : ℕ, ∀ x : List Bool,
      timeBoundedAt (c * (x.length + 1) ^ d) x ≤ ((KTNat x + c : ℕ) : ℕ∞) := by
  have hloop := exists_computableInO_printerLoop
  obtain ⟨c₁, d₁, hprinter⟩ :=
    exists_timeBoundedAt_le_KT_of_printerLoop hloop
  obtain ⟨c₀, hKT⟩ := exists_KT_le_length_add_log
  refine ⟨max c₁ (c₁ * (c₀ + 8) ^ d₁), d₁, ?_⟩
  intro x
  obtain ⟨p, t, hgood, hcost⟩ := (KTWith_le_natCast_iff (A := ∅) (y := [])
    (x := x) (k := KTNat x)).mp (le_of_eq (natCast_KTNat x).symm)
  have hKTupper : KTNat x ≤ x.length + 5 * Nat.size x.length + c₀ := by
    have h := hKT ∅ [] x
    change KT x ≤ ((x.length + 5 * Nat.size x.length + c₀ : ℕ) : ℕ∞) at h
    rw [← natCast_KTNat] at h
    exact_mod_cast h
  have hsize : Nat.size x.length ≤ x.length := Nat.size_le_self _
  have harg : p.length + t + x.length + 1 ≤ (c₀ + 8) * (x.length + 1) := by
    calc
      p.length + t + x.length + 1 ≤ 7 * x.length + c₀ + 1 := by omega
      _ ≤ (c₀ + 8) * (x.length + 1) := by
        have hmul : (c₀ + 8) * (x.length + 1) =
            c₀ * x.length + c₀ + 8 * x.length + 8 := by ring
        rw [hmul]
        omega
  have hargpow : (p.length + t + x.length + 1) ^ d₁ ≤
      ((c₀ + 8) * (x.length + 1)) ^ d₁ := Nat.pow_le_pow_left harg d₁
  have hmulpow : ((c₀ + 8) * (x.length + 1)) ^ d₁ =
      (c₀ + 8) ^ d₁ * (x.length + 1) ^ d₁ := Nat.mul_pow _ _ _
  have hclock : c₁ * (p.length + t + x.length + 1) ^ d₁ ≤
      max c₁ (c₁ * (c₀ + 8) ^ d₁) * (x.length + 1) ^ d₁ := by
    calc
      c₁ * (p.length + t + x.length + 1) ^ d₁ ≤
          c₁ * ((c₀ + 8) * (x.length + 1)) ^ d₁ :=
            Nat.mul_le_mul_left c₁ hargpow
      _ = c₁ * ((c₀ + 8) ^ d₁ * (x.length + 1) ^ d₁) := by rw [hmulpow]
      _ = (c₁ * (c₀ + 8) ^ d₁) * (x.length + 1) ^ d₁ := by ring
      _ ≤ max c₁ (c₁ * (c₀ + 8) ^ d₁) * (x.length + 1) ^ d₁ :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
  calc
    timeBoundedAt (max c₁ (c₁ * (c₀ + 8) ^ d₁) * (x.length + 1) ^ d₁) x ≤
        timeBoundedAt (c₁ * (p.length + t + x.length + 1) ^ d₁) x :=
      timeBoundedAt_anti hclock
    _ ≤ ((p.length + t + c₁ : ℕ) : ℕ∞) := hprinter p t x hgood
    _ ≤ ((KTNat x + max c₁ (c₁ * (c₀ + 8) ^ d₁) : ℕ) : ℕ∞) := by
      exact_mod_cast (show p.length + t + c₁ ≤
        KTNat x + max c₁ (c₁ * (c₀ + 8) ^ d₁) by omega)

/-- `K(x) ≤ KT(x) + c`. -/
theorem exists_plain_le_KT : ∃ c : ℕ, ∀ x : List Bool, plain x ≤ KT x + c := by
  obtain ⟨c, d, htime⟩ := exists_timeBoundedAt_le_KT
  refine ⟨c, ?_⟩
  intro x
  calc
    plain x ≤ timeBoundedAt (c * (x.length + 1) ^ d) x :=
      plain_le_timeBoundedAt _ _
    _ ≤ ((KTNat x + c : ℕ) : ℕ∞) := htime x
    _ = KT x + c := by simp [natCast_KTNat]

/-- `Kt(x) ≤ KT(x) + c ⌈log₂ (|x| + 1)⌉ + c`. -/
theorem exists_levinKt_le_KT :
    ∃ c : ℕ, ∀ x : List Bool,
      levinKt x ≤ KT x + ((c * Nat.clog 2 (x.length + 1) + c : ℕ) : ℕ∞) := by
  obtain ⟨c₀, d₀, htime⟩ := exists_timeBoundedAt_le_KT
  refine ⟨max (2 * c₀) d₀, ?_⟩
  intro x
  let ℓ := Nat.clog 2 (x.length + 1)
  let s := c₀ * (x.length + 1) ^ d₀
  have hlen : x.length + 1 ≤ 2 ^ ℓ := Nat.le_pow_clog Nat.one_lt_two _
  have hc : c₀ ≤ 2 ^ c₀ := Nat.lt_two_pow_self.le
  have hpow : (x.length + 1) ^ d₀ ≤ 2 ^ (d₀ * ℓ) := by
    calc
      (x.length + 1) ^ d₀ ≤ (2 ^ ℓ) ^ d₀ := Nat.pow_le_pow_left hlen _
      _ = 2 ^ (d₀ * ℓ) := by rw [Nat.mul_comm d₀ ℓ, Nat.pow_mul]
  have hs : s ≤ 2 ^ (c₀ + d₀ * ℓ) := by
    dsimp [s]
    calc
      c₀ * (x.length + 1) ^ d₀ ≤ 2 ^ c₀ * 2 ^ (d₀ * ℓ) :=
        Nat.mul_le_mul hc hpow
      _ = 2 ^ (c₀ + d₀ * ℓ) := by rw [← pow_add]
  have hlog : Nat.clog 2 s ≤ c₀ + d₀ * ℓ := Nat.clog_le_of_le_pow hs
  have hcost : c₀ + Nat.clog 2 s ≤ max (2 * c₀) d₀ * ℓ + max (2 * c₀) d₀ := by
    have hdell : d₀ * ℓ ≤ max (2 * c₀) d₀ * ℓ := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hlog' : Nat.clog 2 s ≤ c₀ + max (2 * c₀) d₀ * ℓ :=
      hlog.trans (Nat.add_le_add_left hdell _)
    omega
  calc
    levinKt x ≤ timeBoundedAt s x + Nat.clog 2 s :=
      levinKt_le_timeBoundedAt_add s x
    _ ≤ ((KTNat x + c₀ + Nat.clog 2 s : ℕ) : ℕ∞) := by
      calc
        timeBoundedAt s x + Nat.clog 2 s = Nat.clog 2 s + timeBoundedAt s x := add_comm _ _
        _ ≤ Nat.clog 2 s + (KTNat x + c₀ : ℕ∞) := add_le_add_right (htime x) _
        _ = ((KTNat x + c₀ : ℕ) : ℕ∞) + Nat.clog 2 s := add_comm _ _
        _ = ((KTNat x + c₀ + Nat.clog 2 s : ℕ) : ℕ∞) := by simp [Nat.cast_add, add_assoc]
    _ = KT x + ((c₀ + Nat.clog 2 s : ℕ) : ℕ∞) := by
      simp [natCast_KTNat, Nat.cast_add, add_assoc]
    _ ≤ KT x + ((max (2 * c₀) d₀ * ℓ + max (2 * c₀) d₀ : ℕ) : ℕ∞) := by
      exact add_le_add_right (by exact_mod_cast hcost) _

/-- `Kt(x) ≤ c · KT(x) + c`. -/
theorem exists_levinKt_le_mul_KT : ∃ c : ℕ, ∀ x : List Bool, levinKt x ≤ c * KT x + c := by
  obtain ⟨a, ha⟩ := exists_levinKt_le_KT
  refine ⟨2 * a + 1, ?_⟩
  intro x
  let l := Nat.clog 2 (x.length + 1)
  have hlog : (Nat.log 2 x.length : ℕ∞) ≤ KT x := by
    simpa [KT] using log_length_le_KTWith ∅ [] x
  have hlt : x.length < 2 ^ (Nat.log 2 x.length + 1) := by
    simpa [Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.length)
  have hpow : x.length + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) := Nat.succ_le_of_lt hlt
  have hclogNat : l ≤ Nat.log 2 x.length + 1 := Nat.clog_le_of_le_pow hpow
  have hclog : (l : ℕ∞) ≤ KT x + 1 := by
    calc
      (l : ℕ∞) ≤ (Nat.log 2 x.length + 1 : ℕ∞) := ENat.natCast_le_natCast.mpr hclogNat
      _ = (Nat.log 2 x.length : ℕ∞) + 1 := by simp
      _ ≤ KT x + 1 := by simpa [add_comm] using add_le_add_right hlog 1
  have hscaled : (a * l + a : ℕ∞) ≤ (a : ℕ∞) * (KT x + 1) + a := by
    calc
      (a * l + a : ℕ∞) = (a : ℕ∞) * l + a := by simp
      _ ≤ (a : ℕ∞) * (KT x + 1) + a := by gcongr
  have hmajor : KT x + ((a * l + a : ℕ) : ℕ∞) ≤
      (2 * a + 1 : ℕ∞) * KT x + (2 * a + 1 : ℕ∞) := by
    calc
      KT x + ((a * l + a : ℕ) : ℕ∞) ≤ KT x + ((a : ℕ∞) * (KT x + 1) + a) :=
        add_le_add le_rfl (by simpa using hscaled)
      _ = ((a + 1 : ℕ) : ℕ∞) * KT x + (2 * a : ℕ∞) := by push_cast; ring
      _ ≤ (2 * a + 1 : ℕ∞) * KT x + (2 * a + 1 : ℕ∞) := by
        have hcoef : ((a + 1 : ℕ) : ℕ∞) ≤ (2 * a + 1 : ℕ∞) :=
          by exact_mod_cast (show a + 1 ≤ 2 * a + 1 by omega)
        have hconst : (2 * a : ℕ∞) ≤ (2 * a + 1 : ℕ∞) :=
          by exact_mod_cast (show 2 * a ≤ 2 * a + 1 by omega)
        exact add_le_add (mul_le_mul_of_nonneg_right hcoef (by positivity)) hconst
  calc
    levinKt x ≤ KT x + ((a * Nat.clog 2 (x.length + 1) + a : ℕ) : ℕ∞) := ha x
    _ = KT x + ((a * l + a : ℕ) : ℕ∞) := by rfl
    _ ≤ (2 * a + 1 : ℕ∞) * KT x + (2 * a + 1 : ℕ∞) := hmajor

end Cslib.Kolmogorov
