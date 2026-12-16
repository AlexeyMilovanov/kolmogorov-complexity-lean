/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.MKtP
public import CslibFrontier.Computability.Kolmogorov.MINKT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import KolmogorovFrontier.Shared.RandomAccess

/-!
# Random-access and oracle Kolmogorov measures

Random-access Kolmogorov complexity in the sense of Allender: a program describes `x` in time `t`
if, for every position `j ≤ |x|` and every candidate symbol (a bit or the end marker), the
random-access description decoded from the program, given random access to the program's payload,
to a condition word `y`, and to an oracle `A`, halts within `t` steps and accepts exactly when the
candidate is the `j`-th symbol of `x`. The measure `KT` charges the length of the program plus `t`.
Oracle time-bounded complexity uses the global output of a random-access description instead.

## Main definitions

* `Cslib.Kolmogorov.raAccept`, `Cslib.Kolmogorov.RAGood`, `Cslib.Kolmogorov.raMethod`: per-bit
  random-access description.
* `Cslib.Kolmogorov.oracleUniversalTM`, `Cslib.Kolmogorov.condOracleUniversalTM`: global-output
  oracle description methods.
* `Cslib.Kolmogorov.KTWith`, `Cslib.Kolmogorov.KT`, `Cslib.Kolmogorov.KTNat`,
  `Cslib.Kolmogorov.condKT`, `Cslib.Kolmogorov.KTOracle`, `Cslib.Kolmogorov.raKtWith`,
  `Cslib.Kolmogorov.raTimeBoundedAtWith`: random-access measures.
* `Cslib.Kolmogorov.timeBoundedAtWith`, `Cslib.Kolmogorov.timeBoundedWith`,
  `Cslib.Kolmogorov.condTimeBoundedAtWith`, `Cslib.Kolmogorov.levinKtWith`: oracle measures.
* `Cslib.Kolmogorov.MKTPWith`, `Cslib.Kolmogorov.MKTP`, `Cslib.Kolmogorov.MINKTWith`: decision
  problems.

## Main results

* `Cslib.Kolmogorov.KTWith_le_natCast_iff`: witness characterization of `KTWith`.
* `Cslib.Kolmogorov.exists_timeBoundedAtWith_le_timeBoundedAt`,
  `Cslib.Kolmogorov.exists_condTimeBoundedAtWith_le_condTimeBoundedAt`: oracle measures are at most
  the plain ones up to an additive constant.

## References

* E. Allender, *When Worlds Collide: Derandomization, Lower Bounds, and Kolmogorov Complexity*,
  FSTTCS 2001, LNCS 2245.
-/

@[expose] public section

namespace Cslib.Kolmogorov

/-- The input of a per-bit query: a position `j` (binary), a candidate symbol (a bit, or `none` for
the end marker), and the payload of the program. -/
abbrev encRAInput : (ℕ × Option Bool) × List Bool ↪ List Bool :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
    Turing.MultiTapeTM.encBits

/-- The answer of program `p` to the query "is the `j`-th symbol `b`?" within `t` steps, with
oracle `A` and random-access condition `y`: `some` of the acceptance bit if the run of the decoded
random-access description has halted, and `none` otherwise. -/
noncomputable def raAccept (A : Set (List Bool)) (y p : List Bool)
    (j : ℕ) (b : Option Bool) (t : ℕ) : Option Bool :=
  let D := Turing.MultiTapeTM.Universal.decodeRADesc (Cslib.Encoding.undelimit p)
  let d := Cslib.Encoding.dropDelimited p
  let c := D.runFor d y A ((encRAInput ((j, b), d)).map Turing.MultiTapeTM.Universal.eBit) t
  if c.ordinary.state.isNone then
    some (decide (c.output = [Turing.MultiTapeTM.Universal.eBit true]))
  else none

/-- Program `p` describes `x` within `t` steps: for every position `j ≤ |x|` and every candidate
symbol `b`, it answers whether `x[j]? = b` correctly within `t` steps. -/
def RAGood (A : Set (List Bool)) (y p x : List Bool) (t : ℕ) : Prop :=
  ∀ j ≤ x.length, ∀ b : Option Bool, raAccept A y p j b t = some (decide (x[j]? = b))

/-- Random-access descriptions remain valid for larger time bounds. -/
theorem RAGood.mono {A : Set (List Bool)} {y p x : List Bool} {t₁ t₂ : ℕ}
    (h : RAGood A y p x t₁) (ht : t₁ ≤ t₂) : RAGood A y p x t₂ := by
  intro j hj b
  let D := Turing.MultiTapeTM.Universal.decodeRADesc (Cslib.Encoding.undelimit p)
  let d := Cslib.Encoding.dropDelimited p
  let q := (encRAInput ((j, b), d)).map Turing.MultiTapeTM.Universal.eBit
  have h₁ :
      (if (D.runFor d y A q t₁).ordinary.state.isNone then
        some (decide ((D.runFor d y A q t₁).output =
          [Turing.MultiTapeTM.Universal.eBit true])) else none) =
        some (decide (x[j]? = b)) := by
    simpa [raAccept, D, d, q] using h j hj b
  have hhalt : (D.runFor d y A q t₁).ordinary.state = none := by
    cases hstate : (D.runFor d y A q t₁).ordinary.state with
    | none => rfl
    | some s => simp [hstate] at h₁
  have hrun : D.runFor d y A q t₂ = D.runFor d y A q t₁ :=
    Turing.MultiTapeTM.Universal.RADesc.runFor_mono_halted D d y A q hhalt ht
  change
    (if (D.runFor d y A q t₂).ordinary.state.isNone then
      some (decide ((D.runFor d y A q t₂).output =
        [Turing.MultiTapeTM.Universal.eBit true])) else none) =
      some (decide (x[j]? = b))
  rw [hrun]
  exact h₁

/-- A program describes at most one string. -/
theorem RAGood.unique {A : Set (List Bool)} {y p x x' : List Bool} {t₁ t₂ : ℕ}
    (h : RAGood A y p x t₁) (h' : RAGood A y p x' t₂) : x = x' := by
  let T := max t₁ t₂
  have hx : RAGood A y p x T := h.mono (Nat.le_max_left _ _)
  have hx' : RAGood A y p x' T := h'.mono (Nat.le_max_right _ _)
  have hlen₁ : x'.length ≤ x.length := by
    by_contra hnot
    have hlt : x.length < x'.length := Nat.lt_of_not_ge hnot
    have hq := hx x.length le_rfl none
    have hq' := hx' x.length (Nat.le_of_lt hlt) none
    have hdec : decide (x'[x.length]? = none) = true := by
      simpa using Option.some.inj (hq'.symm.trans hq)
    have hnone : x'[x.length]? = none := of_decide_eq_true hdec
    have hbound : x'.length ≤ x.length := List.getElem?_eq_none_iff.mp hnone
    omega
  have hlen₂ : x.length ≤ x'.length := by
    by_contra hnot
    have hlt : x'.length < x.length := Nat.lt_of_not_ge hnot
    have hq := hx' x'.length le_rfl none
    have hq' := hx x'.length (Nat.le_of_lt hlt) none
    have hdec : decide (x[x'.length]? = none) = true := by
      simpa using Option.some.inj (hq'.symm.trans hq)
    have hnone : x[x'.length]? = none := of_decide_eq_true hdec
    have hbound : x.length ≤ x'.length := List.getElem?_eq_none_iff.mp hnone
    omega
  have hlen : x.length = x'.length := Nat.le_antisymm hlen₂ hlen₁
  have hget : ∀ i, i < x.length → x[i]? = x'[i]? := by
    intro i hi
    have hq := hx i (Nat.le_of_lt hi) (x[i]?)
    have hq' := hx' i (by omega) (x[i]?)
    have hdec : decide (x'[i]? = x[i]?) = true := by
      simpa using Option.some.inj (hq'.symm.trans hq)
    exact (of_decide_eq_true hdec).symm
  apply List.ext_getElem hlen
  intro i hi hi'
  exact Option.some.inj (by
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using hget i hi)

/-- No program describes a string in zero steps. -/
theorem not_raGood_zero (A : Set (List Bool)) (y p x : List Bool) : ¬ RAGood A y p x 0 := by
  intro h
  have h0 := h 0 (Nat.zero_le _) none
  simp [raAccept, Turing.MultiTapeTM.Universal.RADesc.runFor,
    Turing.MultiTapeTM.Universal.RADesc.init, Turing.MultiTapeTM.Universal.init] at h0

/-- The clocked output of the program `p`: the string that `p` describes within `t` steps, if
there is one. -/
noncomputable def raOutputAt (A : Set (List Bool)) (y p : List Bool) (t : ℕ) :
    Option (List Bool) :=
  open Classical in if h : ∃ x, RAGood A y p x t then some (Classical.choose h) else none

/-- The output of a program persists when the time bound grows by one step. -/
theorem raOutputAt_succ_of_eq_some {A : Set (List Bool)} {y p : List Bool} ⦃t : ℕ⦄
    ⦃x : List Bool⦄ (h : raOutputAt A y p t = some x) : raOutputAt A y p (t + 1) = some x := by
  classical
  by_cases hgood : ∃ z, RAGood A y p z t
  · have hx : Classical.choose hgood = x := by
      simpa [raOutputAt, hgood] using h
    have hgoodX : RAGood A y p x t := by
      rw [← hx]
      exact Classical.choose_spec hgood
    have hgoodX' : RAGood A y p x (t + 1) :=
      hgoodX.mono (Nat.le_succ t)
    have hnext : ∃ z, RAGood A y p z (t + 1) := ⟨x, hgoodX'⟩
    have hchoose : Classical.choose hnext = x :=
      RAGood.unique (Classical.choose_spec hnext) hgoodX'
    simp [raOutputAt, hnext, hchoose]
  · simp [raOutputAt, hgood] at h

/-- The per-bit random-access description method with oracle `A` and random-access condition `y`:
program `p` outputs `x` at time `t` when it describes `x` within `t` steps. -/
noncomputable def raMethod (A : Set (List Bool)) (y : List Bool) :
    DescriptionMethod (List Bool) where
  run p := ⟨raOutputAt A y p, raOutputAt_succ_of_eq_some⟩

/-- The clocked output of `raMethod` is exactly the described string. -/
theorem mem_raMethod_runFor_iff {A : Set (List Bool)} {y p x : List Bool} {t : ℕ} :
    x ∈ ((raMethod A y).run p).runFor t ↔ RAGood A y p x t := by
  change x ∈ raOutputAt A y p t ↔ RAGood A y p x t
  rw [raOutputAt]
  classical
  by_cases h : ∃ z, RAGood A y p z t
  · simp only [dite_eq_left h, Option.mem_def, Option.some.injEq]
    constructor
    · intro hx
      simpa [hx] using Classical.choose_spec h
    · intro hx
      exact RAGood.unique (Classical.choose_spec h) hx
  · simp only [dite_eq_right h, Option.mem_def]
    constructor
    · intro hx
      cases hx
    · intro hx
      exact (h ⟨x, hx⟩).elim

/-- Global-output oracle run: decode a random-access description from the framed head of `p`, run
it with oracle `A` for `t` steps on the payload of `p`, and return its output if it has halted. -/
noncomputable def oracleUniversalTMRunFor (A : Set (List Bool)) (p : List Bool) (t : ℕ) :
    Option (List Bool) :=
  let D := Turing.MultiTapeTM.Universal.decodeRADesc (Cslib.Encoding.undelimit p)
  let c := D.runFor [] [] A
    ((Cslib.Encoding.dropDelimited p).map Turing.MultiTapeTM.Universal.eBit) t
  if c.ordinary.state.isNone then some (c.output.map (· != 0)) else none

/-- Conditional global-output oracle run on program `p` and condition `y`, placed sequentially on
the input as for the conditional universal machine. -/
noncomputable def condOracleRunFor (A : Set (List Bool)) (p y : List Bool) (t : ℕ) :
    Option (List Bool) :=
  oracleUniversalTMRunFor A (DescriptionMethod.condUniversalTMProgram p y) t

/-- Outputs of oracle runs persist for larger time bounds. -/
theorem oracleUniversalTMRunFor_mono (A : Set (List Bool)) (p : List Bool) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {x : List Bool} (h : x ∈ oracleUniversalTMRunFor A p t₁) :
    x ∈ oracleUniversalTMRunFor A p t₂ := by
  let D := Turing.MultiTapeTM.Universal.decodeRADesc (Cslib.Encoding.undelimit p)
  let q := (Cslib.Encoding.dropDelimited p).map Turing.MultiTapeTM.Universal.eBit
  let c := D.runFor [] [] A q t₁
  change x ∈ (if c.ordinary.state.isNone then some (c.output.map (· != 0)) else none) at h
  have hhalt : c.ordinary.state = none := by
    cases hstate : c.ordinary.state with
    | none => rfl
    | some s => simp [hstate] at h
  have hrun : D.runFor [] [] A q t₂ = D.runFor [] [] A q t₁ :=
    Turing.MultiTapeTM.Universal.RADesc.runFor_mono_halted D [] [] A q hhalt ht
  change x ∈ (if (D.runFor [] [] A q t₂).ordinary.state.isNone then
    some ((D.runFor [] [] A q t₂).output.map (· != 0)) else none)
  rw [hrun]
  exact h

/-- The global-output oracle universal description method with oracle `A`. -/
noncomputable def oracleUniversalTM (A : Set (List Bool)) : DescriptionMethod (List Bool) where
  run p := ⟨oracleUniversalTMRunFor A p,
    fun t _ hx => oracleUniversalTMRunFor_mono A p t.le_succ hx⟩

/-- The conditional global-output oracle universal description method with oracle `A` and
condition `y`. -/
noncomputable def condOracleUniversalTM (A : Set (List Bool)) (y : List Bool) :
    DescriptionMethod (List Bool) where
  run p := (oracleUniversalTM A).run (DescriptionMethod.condUniversalTMProgram p y)

/-- Prefixing the framed description of a program by `raPlainPrefix` turns it into an oracle
program with the same clocked output as the plain universal run. -/
theorem oracleUniversalTMRunFor_raPlainPrefix (A : Set (List Bool)) (p : List Bool) (t : ℕ) :
    oracleUniversalTMRunFor A
      (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.raPlainPrefix ++
        Cslib.Encoding.undelimit p) ++ Cslib.Encoding.dropDelimited p) t =
    DescriptionMethod.universalTMRunFor p t := by
  unfold oracleUniversalTMRunFor DescriptionMethod.universalTMRunFor
  rw [Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append,
    Turing.MultiTapeTM.Universal.decodeRADesc_raPlainPrefix_append]
  dsimp only
  let d := Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit p)
  let x := (Cslib.Encoding.dropDelimited p).map Turing.MultiTapeTM.Universal.eBit
  have hrun := Turing.MultiTapeTM.Universal.RADesc.runFor_of_extra_nil d [] [] A x t
  have hstate :
      ((⟨false, false, [], d⟩ : Turing.MultiTapeTM.Universal.RADesc).runFor
        [] [] A x t).ordinary.state.isNone =
        ((Turing.MultiTapeTM.Universal.stepOut d x)^[t]
          (Turing.MultiTapeTM.Universal.init d, [])).1.state.isNone := by
    exact congrArg (fun z : Turing.MultiTapeTM.Universal.SCfg × List ℕ => z.1.state.isNone)
      hrun
  have houtput :
      ((⟨false, false, [], d⟩ : Turing.MultiTapeTM.Universal.RADesc).runFor
        [] [] A x t).output.map (· != 0) =
        (((Turing.MultiTapeTM.Universal.stepOut d x)^[t]
          (Turing.MultiTapeTM.Universal.init d, [])).2.map (· != 0)) := by
    exact congrArg (fun z : Turing.MultiTapeTM.Universal.SCfg × List ℕ =>
      z.2.map (· != 0)) hrun
  rw [hstate, houtput]
  simp [d, x, Turing.MultiTapeTM.Universal.Desc.runFor, Turing.MultiTapeTM.Universal.simulate]

/-- The conditional form of `oracleUniversalTMRunFor_raPlainPrefix`. -/
theorem condOracleRunFor_raPlainPrefix (A : Set (List Bool)) (p y : List Bool) (t : ℕ) :
    condOracleRunFor A
      (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.raPlainPrefix ++
        Cslib.Encoding.undelimit p) ++ Cslib.Encoding.dropDelimited p) y t =
    DescriptionMethod.condUniversalTMRunFor p y t := by
  simpa [condOracleRunFor, DescriptionMethod.condUniversalTMRunFor,
    DescriptionMethod.condUniversalTMProgram] using
    (oracleUniversalTMRunFor_raPlainPrefix A
      (DescriptionMethod.condUniversalTMProgram p y) t)

/-- Allender's random-access complexity `KT^A(x | y) = min_t (C^t_{RA,A,y}(x) + t)`: the least
`|p| + t` over programs `p` that describe `x` within `t` steps with oracle `A` and random-access
condition `y`. -/
noncomputable def KTWith (A : Set (List Bool)) (y x : List Bool) : ℕ∞ :=
  ⨅ t : ℕ, (raMethod A y).etimeBoundedComplexity t x + (t : ℕ∞)

/-- Random-access complexity `KT(x)`, without oracle and condition. -/
noncomputable abbrev KT (x : List Bool) : ℕ∞ := KTWith ∅ [] x

/-- `KT(x)` as a natural number. -/
noncomputable def KTNat (x : List Bool) : ℕ := (KT x).toNat

/-- Conditional random-access complexity `KT(x | y)`, with random access to `y`. -/
noncomputable abbrev condKT (x y : List Bool) : ℕ∞ := KTWith ∅ y x

/-- Oracle random-access complexity `KT^A(x)`. -/
noncomputable abbrev KTOracle (A : Set (List Bool)) (x : List Bool) : ℕ∞ := KTWith A [] x

/-- Per-bit random-access Levin complexity: the least `|p| + ⌈log₂ t⌉` over random-access
descriptions of `x` within `t` steps. -/
noncomputable def raKtWith (A : Set (List Bool)) (y x : List Bool) : ℕ∞ :=
  ⨅ t : ℕ, (raMethod A y).etimeBoundedComplexity t x + (Nat.clog 2 t : ℕ∞)

/-- Per-bit random-access time-bounded complexity at time `t`. -/
noncomputable def raTimeBoundedAtWith (A : Set (List Bool)) (t : ℕ) (x y : List Bool) : ℕ∞ :=
  (raMethod A y).etimeBoundedComplexity t x

/-- `KT^A(x | y) ≤ k` if and only if some program `p` describes `x` within `t` steps with
`|p| + t ≤ k`. -/
theorem KTWith_le_natCast_iff {A : Set (List Bool)} {y x : List Bool} {k : ℕ} :
    KTWith A y x ≤ (k : ℕ∞) ↔ ∃ (p : List Bool) (t : ℕ), RAGood A y p x t ∧ p.length + t ≤ k := by
  rw [KTWith]
  have := DescriptionMethod.iInf_etimeBoundedComplexity_add_le_natCast_iff
    (M := raMethod A y) (w := id) (x := x) (k := k)
  simp only [id] at this
  rw [this]
  simp only [mem_raMethod_runFor_iff]

/-- Global-output oracle time-bounded complexity `K^{t,A}(x)`. -/
noncomputable def timeBoundedAtWith (A : Set (List Bool)) (t : ℕ) (x : List Bool) : ℕ∞ :=
  (oracleUniversalTM A).etimeBoundedComplexity t x

/-- Oracle time-bounded complexity with a time bound depending on the length of `x`. -/
noncomputable def timeBoundedWith (A : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  timeBoundedAtWith A (t x.length) x

/-- Conditional oracle time-bounded complexity `K^{t,A}(x | y)`. -/
noncomputable def condTimeBoundedAtWith (A : Set (List Bool)) (t : ℕ) (x y : List Bool) : ℕ∞ :=
  (condOracleUniversalTM A y).etimeBoundedComplexity t x

/-- Oracle Levin complexity `Kt^A(x) = min_s (K^{s,A}(x) + ⌈log₂ s⌉)`. -/
noncomputable def levinKtWith (A : Set (List Bool)) (x : List Bool) : ℕ∞ :=
  ⨅ s : ℕ, timeBoundedAtWith A s x + (Nat.clog 2 s : ℕ∞)

/-- Oracle time-bounded complexity is at most plain time-bounded complexity plus a constant
independent of the oracle, the time bound, and the string. -/
theorem exists_timeBoundedAtWith_le_timeBoundedAt :
    ∃ c : ℕ, ∀ (A : Set (List Bool)) (t : ℕ) (x : List Bool),
      timeBoundedAtWith A t x ≤ timeBoundedAt t x + c := by
  let c := 2 * Turing.MultiTapeTM.Universal.raPlainPrefix.length + 1
  refine ⟨c, ?_⟩
  intro A t x
  by_cases htop : timeBoundedAt t x = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨p, hpLen, hpRun⟩ :=
      timeBoundedAt_le_natCast_iff.mp (by rw [hk])
    let q := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.raPlainPrefix ++
      Cslib.Encoding.undelimit p) ++ Cslib.Encoding.dropDelimited p
    have hqRun : x ∈ ((oracleUniversalTM A).run q).runFor t := by
      change x ∈ oracleUniversalTMRunFor A q t
      rw [oracleUniversalTMRunFor_raPlainPrefix]
      exact hpRun
    have hqLen : q.length ≤ p.length + c := by
      have hsplit : 2 * (Cslib.Encoding.undelimit p).length +
          (Cslib.Encoding.dropDelimited p).length ≤ p.length :=
        Turing.MultiTapeTM.length_undelimit_add_dropDelimited_le p
      simp only [q, c, List.length_append, Cslib.Encoding.length_delimit]
      omega
    have hcost : timeBoundedAtWith A t x ≤ (q.length : ℕ∞) := by
      change (oracleUniversalTM A).etimeBoundedComplexity t x ≤ (q.length : ℕ∞)
      exact DescriptionMethod.etimeBoundedComplexity_le_length hqRun
    calc
      timeBoundedAtWith A t x ≤ (q.length : ℕ∞) := hcost
      _ ≤ (p.length + c : ℕ∞) := by exact_mod_cast hqLen
      _ ≤ (k + c : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hpLen c
      _ = timeBoundedAt t x + c := by rw [hk]

/-- The conditional form of `exists_timeBoundedAtWith_le_timeBoundedAt`. -/
theorem exists_condTimeBoundedAtWith_le_condTimeBoundedAt :
    ∃ c : ℕ, ∀ (A : Set (List Bool)) (t : ℕ) (x y : List Bool),
      condTimeBoundedAtWith A t x y ≤ condTimeBoundedAt t x y + c := by
  let c := 2 * Turing.MultiTapeTM.Universal.raPlainPrefix.length + 1
  refine ⟨c, ?_⟩
  intro A t x y
  by_cases htop : condTimeBoundedAt t x y = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨p, hpLen, hpRun⟩ :=
      condTimeBoundedAt_le_natCast_iff.mp (by rw [hk])
    let q := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.raPlainPrefix ++
      Cslib.Encoding.undelimit p) ++ Cslib.Encoding.dropDelimited p
    have hqRun : x ∈ ((condOracleUniversalTM A y).run q).runFor t := by
      change x ∈ condOracleRunFor A q y t
      rw [condOracleRunFor_raPlainPrefix]
      exact hpRun
    have hqLen : q.length ≤ p.length + c := by
      have hsplit : 2 * (Cslib.Encoding.undelimit p).length +
          (Cslib.Encoding.dropDelimited p).length ≤ p.length :=
        Turing.MultiTapeTM.length_undelimit_add_dropDelimited_le p
      simp only [q, c, List.length_append, Cslib.Encoding.length_delimit]
      omega
    have hcost : condTimeBoundedAtWith A t x y ≤ (q.length : ℕ∞) := by
      change (condOracleUniversalTM A y).etimeBoundedComplexity t x ≤ (q.length : ℕ∞)
      exact DescriptionMethod.etimeBoundedComplexity_le_length hqRun
    calc
      condTimeBoundedAtWith A t x y ≤ (q.length : ℕ∞) := hcost
      _ ≤ (p.length + c : ℕ∞) := by exact_mod_cast hqLen
      _ ≤ (k + c : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hpLen c
      _ = condTimeBoundedAt t x y + c := by rw [hk]

/-- The oracle minimum random-access complexity problem: instances `(x, s)` with
`KT^A(x) ≤ s`. -/
def MKTPWith (A : Set (List Bool)) : Set MKtPInstance :=
  {i | KTWith A [] i.word ≤ (i.threshold : ℕ∞)}

/-- The minimum random-access complexity problem `MKTP`: instances `(x, s)` with `KT(x) ≤ s`. -/
abbrev MKTP : Set MKtPInstance := MKTPWith ∅

/-- Membership in `MKTPWith A` is witnessed by a program `p` and a time `t` with
`|p| + t ≤ s`. -/
theorem mem_MKTPWith_iff {A : Set (List Bool)} {i : MKtPInstance} :
    i ∈ MKTPWith A ↔ ∃ p t, RAGood A [] p i.word t ∧ p.length + t ≤ i.threshold :=
  KTWith_le_natCast_iff

/-- The oracle minimum time-bounded complexity problem: instances `(x, t, s)` with
`K^{t,A}(x) ≤ s`. -/
def MINKTWith (A : Set (List Bool)) : Set Cslib.Kolmogorov.MINKT.Instance :=
  {i | Cslib.Kolmogorov.timeBoundedAtWith A i.time i.string ≤ (i.size : ℕ∞)}

/-- Membership in `MINKTWith A` is witnessed by an oracle program of length at most `s` that
outputs `x` within `t` steps. -/
theorem mem_MINKTWith_iff {A : Set (List Bool)} {i : Cslib.Kolmogorov.MINKT.Instance} :
    i ∈ MINKTWith A ↔
      ∃ p, i.string ∈ oracleUniversalTMRunFor A p i.time ∧ p.length ≤ i.size := by
  change timeBoundedAtWith A i.time i.string ≤ (i.size : ℕ∞) ↔ _
  rw [timeBoundedAtWith, DescriptionMethod.etimeBoundedComplexity_le_natCast_iff]
  constructor
  · rintro ⟨p, hlen, hout⟩
    exact ⟨p, by simpa [oracleUniversalTM, Computation.runFor] using hout, hlen⟩
  · rintro ⟨p, hout, hlen⟩
    exact ⟨p, hlen, by simpa [oracleUniversalTM, Computation.runFor] using hout⟩

end Cslib.Kolmogorov
