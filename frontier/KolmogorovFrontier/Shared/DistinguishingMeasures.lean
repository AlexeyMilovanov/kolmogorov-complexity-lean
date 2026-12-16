/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import KolmogorovFrontier.Shared.RAMeasures
public import KolmogorovFrontier.Shared.Nondeterministic

/-!
# Distinguishing and nondeterministic complexity

Time-bounded distinguishing complexity `CD^t(x | y)` (Sipser; Buhrman, Fortnow and Laplante) is the
length of a shortest program that, given `z` of the length of `x` and `y`, halts within `t` steps
on every candidate and accepts exactly `z = x`. Nondeterministic distinguishing complexity
`CND^t` and nondeterministic producing complexity `nK^t` use programs with a mode bit: the bit
`false` selects the deterministic semantics, the bit `true` the nondeterministic one. At the same
clock, `CND^t ≤ CD^t + 1` and `nK^t ≤ K^t + 1`.

## Main definitions

* `Cslib.Kolmogorov.DistinguishesWith`, `Cslib.Kolmogorov.cdLenWith`,
  `Cslib.Kolmogorov.cdLenAt`, `Cslib.Kolmogorov.cdAt`, `Cslib.Kolmogorov.cdLen`,
  `Cslib.Kolmogorov.cdLenOracleAt`: distinguishing complexity.
* `Cslib.Kolmogorov.NDistinguishesAt`, `Cslib.Kolmogorov.cndLenAt`: nondeterministic
  distinguishing complexity.
* `Cslib.Kolmogorov.NProducesNdAt`, `Cslib.Kolmogorov.NProducesAt`, `Cslib.Kolmogorov.nKAt`:
  nondeterministic producing complexity.

## Main results

* `Cslib.Kolmogorov.cndLenAt_le_cdLenAt_add_one`: `CND^t(x | y) ≤ CD^t(x | y) + 1`.
* `Cslib.Kolmogorov.nKAt_le_condTimeBoundedAt_add_one`: `nK^t(x | y) ≤ K^t(x | y) + 1`.

## References

* H. Buhrman, L. Fortnow, S. Laplante, *Resource-bounded Kolmogorov complexity revisited*,
  SIAM J. Comput. 31(3), 2002.
-/

public section

namespace Cslib.Kolmogorov

/-- Program `p` distinguishes `x` among the candidates `C` given `y` within `t` steps of the
clocked evaluator `run`: on every candidate `z ∈ C` the run on `(z, y)` halts with an output that
is `[true]` exactly when `z = x`. -/
def DistinguishesWith (run : List Bool → List Bool → ℕ → Option (List Bool))
    (C : Set (List Bool)) (t : ℕ) (p x y : List Bool) : Prop :=
  ∀ z ∈ C, ∃ o,
    run p
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (z, y)) t
      = some o ∧ (o = [true] ↔ z = x)

/-- Distinguishing complexity for the evaluator `run`: the least length of a program
distinguishing `x` among the strings of its length. -/
noncomputable def cdLenWith (run : List Bool → List Bool → ℕ → Option (List Bool))
    (t : ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : DistinguishesWith run {z | z.length = x.length} t p x y),
    (p.length : ℕ∞)

/-- Time-bounded distinguishing complexity `CD^t(x | y)`. -/
noncomputable abbrev cdLenAt (t : ℕ) (x y : List Bool) : ℕ∞ :=
  cdLenWith DescriptionMethod.condUniversalTMRunFor t x y

/-- Distinguishing complexity with all strings as candidates. -/
noncomputable def cdAt (t : ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool)
    (_ : DistinguishesWith DescriptionMethod.condUniversalTMRunFor Set.univ t p x y),
    (p.length : ℕ∞)

/-- Distinguishing complexity with a time bound depending on the length of `x`. -/
noncomputable def cdLen (t : ℕ → ℕ) (x y : List Bool) : ℕ∞ :=
  cdLenAt (t x.length) x y

/-- Oracle distinguishing complexity `CD^{t,A}(x | y)`. -/
noncomputable abbrev cdLenOracleAt (A : Set (List Bool)) (t : ℕ) (x y : List Bool) : ℕ∞ :=
  cdLenWith (condOracleRunFor A) t x y

/-- `CD^t(x | y)` is antitone in `t`. -/
theorem cdLenAt_antitone (x y : List Bool) : Antitone fun t => cdLenAt t x y := by
  intro t₁ t₂ ht
  change cdLenWith DescriptionMethod.condUniversalTMRunFor t₂ x y ≤
    cdLenWith DescriptionMethod.condUniversalTMRunFor t₁ x y
  unfold cdLenWith
  apply le_iInf₂
  intro p hp
  apply iInf₂_le p
  intro z hz
  obtain ⟨o, ho, hout⟩ := hp z hz
  refine ⟨o, ?_, hout⟩
  have hmem : o ∈ DescriptionMethod.condUniversalTMRunFor p
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits (z, y)) t₁ :=
    Option.mem_def.symm.mp ho
  have hmem' := DescriptionMethod.condUniversalTMRunFor_mono p
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits (z, y)) ht hmem
  exact Option.mem_def.mp hmem'

/-- `CD^{t,A}(x | y)` is antitone in `t`. -/
theorem cdLenOracleAt_antitone (A : Set (List Bool)) (x y : List Bool) :
    Antitone fun t => cdLenOracleAt A t x y := by
  intro t₁ t₂ ht
  change cdLenWith (condOracleRunFor A) t₂ x y ≤
    cdLenWith (condOracleRunFor A) t₁ x y
  unfold cdLenWith
  apply le_iInf₂
  intro p hp
  have hp' : DistinguishesWith (condOracleRunFor A)
      {z | z.length = x.length} t₂ p x y := by
    intro z hz
    obtain ⟨o, ho, hout⟩ := hp z hz
    let zy := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits (z, y)
    have hm : o ∈ condOracleRunFor A p zy t₁ := Option.mem_def.symm.mp ho
    change o ∈ oracleUniversalTMRunFor A
      (DescriptionMethod.condUniversalTMProgram p zy) t₁ at hm
    have hm' := oracleUniversalTMRunFor_mono A
      (DescriptionMethod.condUniversalTMProgram p zy) ht hm
    have ho' : condOracleRunFor A p zy t₂ = some o := by
      change oracleUniversalTMRunFor A
        (DescriptionMethod.condUniversalTMProgram p zy) t₂ = some o
      exact Option.mem_def.mp hm'
    exact ⟨o, ho', hout⟩
  exact iInf₂_le (f := fun (p : List Bool)
    (_ : DistinguishesWith (condOracleRunFor A)
      {z | z.length = x.length} t₂ p x y) => (p.length : ℕ∞)) p hp'

/-- Distinguishing among the strings of the same length is easier than among all strings. -/
theorem cdLenAt_le_cdAt (t : ℕ) (x y : List Bool) : cdLenAt t x y ≤ cdAt t x y := by
  simp only [cdLenAt, cdLenWith, cdAt]
  refine le_iInf₂ fun p hp => ?_
  apply iInf₂_le p
  intro z hz
  exact hp z (Set.mem_univ z)

/-- Oracle distinguishing complexity is at most distinguishing complexity plus a constant
independent of the oracle. -/
theorem exists_cdLenOracleAt_le_cdLenAt :
    ∃ c : ℕ, ∀ (A : Set (List Bool)) (t : ℕ) (x y : List Bool),
      cdLenOracleAt A t x y ≤ cdLenAt t x y + c := by
  let c := 2 * Turing.MultiTapeTM.Universal.raPlainPrefix.length + 1
  refine ⟨c, ?_⟩
  intro A t x y
  rcases eq_or_ne (cdLenAt t x y) ⊤ with htop | hfinite
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfinite
    have hlt : cdLenAt t x y < ((k + 1 : ℕ) : ℕ∞) := by
      rw [← hk]
      exact_mod_cast Nat.lt_succ_self k
    simp only [cdLenAt, cdLenWith, iInf_lt_iff] at hlt
    obtain ⟨p, hp, hlen⟩ := hlt
    let q := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.raPlainPrefix ++
      Cslib.Encoding.undelimit p) ++ Cslib.Encoding.dropDelimited p
    have hq : DistinguishesWith (condOracleRunFor A)
        {z | z.length = x.length} t q x y := by
      intro z hz
      obtain ⟨o, ho, hout⟩ := hp z hz
      refine ⟨o, ?_, hout⟩
      exact (condOracleRunFor_raPlainPrefix A p
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits (z, y)) t).trans ho
    have hqLen : q.length ≤ p.length + c := by
      have hsplit : 2 * (Cslib.Encoding.undelimit p).length +
          (Cslib.Encoding.dropDelimited p).length ≤ p.length :=
        Turing.MultiTapeTM.length_undelimit_add_dropDelimited_le p
      simp only [q, c, List.length_append, Cslib.Encoding.length_delimit]
      omega
    have hlen' : p.length ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hlen)
    have hle : cdLenOracleAt A t x y ≤ (q.length : ℕ∞) := by
      change cdLenWith (condOracleRunFor A) t x y ≤ (q.length : ℕ∞)
      unfold cdLenWith
      exact iInf₂_le q hq
    calc
      cdLenOracleAt A t x y ≤ (q.length : ℕ∞) := hle
      _ ≤ ((p.length + c : ℕ) : ℕ∞) := by exact_mod_cast hqLen
      _ ≤ ((k + c : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hlen' c
      _ = cdLenAt t x y + c := by rw [← hk]; push_cast; rfl

/-- Program `p` (with a mode bit) nondeterministically distinguishes `x` among the candidates `C`
given `y` within `t` steps: on every candidate `z ∈ C` it halts on all paths, and it accepts
exactly when `z = x`. -/
def NDistinguishesAt (C : Set (List Bool)) (t : ℕ) (p x y : List Bool) : Prop :=
  ∀ z ∈ C,
    NCondHaltsAt p
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (z, y)) t ∧
    (NCondAcceptsAt p
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (z, y)) t
        ↔ z = x)

/-- Nondeterministic distinguishing complexity `CND^t(x | y)`. -/
noncomputable def cndLenAt (t : ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : NDistinguishesAt {z | z.length = x.length} t p x y), (p.length : ℕ∞)

/-- Nondeterministic production of `x` given `y` within `t` steps: every halted `t`-step path
outputs `x`, and some `t`-step path halts with output `x`. -/
def NProducesNdAt (t : ℕ) (p x y : List Bool) : Prop :=
  let q := DescriptionMethod.condUniversalTMProgram p y
  let d := Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit q)
  let inp := (Cslib.Encoding.dropDelimited q).map Turing.MultiTapeTM.Universal.eBit
  (∀ c out, Turing.MultiTapeTM.Universal.NReachesIn d inp t
    (Turing.MultiTapeTM.Universal.init d, []) (c, out) →
      c.state = none → out.map (· != 0) = x) ∧
  (∃ c out, Turing.MultiTapeTM.Universal.NReachesIn d inp t
    (Turing.MultiTapeTM.Universal.init d, []) (c, out) ∧
    c.state = none ∧ out.map (· != 0) = x)

/-- Production with a mode bit: `false :: p₀` produces `x` when the deterministic conditional run
of `p₀` outputs `x`, `true :: p₀` when `p₀` produces `x` nondeterministically, and the empty
program produces nothing. -/
def NProducesAt (t : ℕ) (p x y : List Bool) : Prop :=
  match p with
  | [] => False
  | false :: p₀ => DescriptionMethod.condUniversalTMRunFor p₀ y t = some x
  | true :: p₀ => NProducesNdAt t p₀ x y

/-- Nondeterministic producing complexity `nK^t(x | y)`. -/
noncomputable def nKAt (t : ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : NProducesAt t p x y), (p.length : ℕ∞)

/-- A nondeterministic path of length `a + b` splits into paths of lengths `a` and `b`. -/
private theorem nReachesIn_split {d : Turing.MultiTapeTM.Universal.Desc}
    {x : List ℕ} {a b : ℕ} {p r : Turing.MultiTapeTM.Universal.SCfg × List ℕ}
    (h : Turing.MultiTapeTM.Universal.NReachesIn d x (a + b) p r) :
    ∃ q, Turing.MultiTapeTM.Universal.NReachesIn d x a p q ∧
      Turing.MultiTapeTM.Universal.NReachesIn d x b q r := by
  induction a generalizing p with
  | zero =>
      simp only [Nat.zero_add] at h
      exact ⟨p, Turing.MultiTapeTM.Universal.NReachesIn.zero p, h⟩
  | succ a ih =>
      have h' : Turing.MultiTapeTM.Universal.NReachesIn d x ((a + b) + 1) p r := by
        have heq : (a + 1) + b = (a + b) + 1 := by omega
        exact heq ▸ h
      cases h' with
      | succ hstep hrest =>
          obtain ⟨q, hpre, hsuf⟩ := ih hrest
          exact ⟨q, Turing.MultiTapeTM.Universal.NReachesIn.succ hstep hpre, hsuf⟩

/-- A nondeterministic path from a halted configuration ends at its starting configuration. -/
private theorem nReachesIn_eq_of_halted {d : Turing.MultiTapeTM.Universal.Desc}
    {x : List ℕ} {k : ℕ} {p r : Turing.MultiTapeTM.Universal.SCfg × List ℕ}
    (h : Turing.MultiTapeTM.Universal.NReachesIn d x k p r)
    (hhalt : p.1.state = none) : r = p := by
  induction h with
  | zero p => rfl
  | @succ k p₁ p₂ p₃ hstep hrest ih =>
      have hp₂ : p₂ = p₁ := by
        simpa only [Turing.MultiTapeTM.Universal.NStepTotal, hhalt] using hstep
      subst p₂
      exact ih hhalt

/-- A halted configuration has a stationary nondeterministic path of every length. -/
private theorem nReachesIn_stutter_of_halted {d : Turing.MultiTapeTM.Universal.Desc}
    {x : List ℕ} {k : ℕ} {p : Turing.MultiTapeTM.Universal.SCfg × List ℕ}
    (hhalt : p.1.state = none) :
    Turing.MultiTapeTM.Universal.NReachesIn d x k p p := by
  induction k with
  | zero => exact Turing.MultiTapeTM.Universal.NReachesIn.zero p
  | succ k ih =>
      have hstep : Turing.MultiTapeTM.Universal.NStepTotal d x p p := by
        simp only [Turing.MultiTapeTM.Universal.NStepTotal, hhalt]
      exact Turing.MultiTapeTM.Universal.NReachesIn.succ hstep ih

/-- Consecutive nondeterministic paths concatenate to a path of the sum length. -/
private theorem nReachesIn_append {d : Turing.MultiTapeTM.Universal.Desc}
    {x : List ℕ} {a b : ℕ} {p q r : Turing.MultiTapeTM.Universal.SCfg × List ℕ}
    (h₁ : Turing.MultiTapeTM.Universal.NReachesIn d x a p q)
    (h₂ : Turing.MultiTapeTM.Universal.NReachesIn d x b q r) :
    Turing.MultiTapeTM.Universal.NReachesIn d x (a + b) p r := by
  induction h₁ generalizing r with
  | zero p => simpa using h₂
  | @succ t p₁ p₂ p₃ hstep hrest ih =>
      have htail := ih h₂
      have hpath := Turing.MultiTapeTM.Universal.NReachesIn.succ hstep htail
      have heq : (t + b) + 1 = (t + 1) + b := by omega
      exact heq ▸ hpath

/-- A path that has halted at its endpoint extends to every greater time bound. -/
private theorem nReachesIn_mono_of_halted {d : Turing.MultiTapeTM.Universal.Desc}
    {x : List ℕ} {t₁ t₂ : ℕ} {p c : Turing.MultiTapeTM.Universal.SCfg × List ℕ}
    (h : Turing.MultiTapeTM.Universal.NReachesIn d x t₁ p c) (hhalt : c.1.state = none)
    (ht : t₁ ≤ t₂) : Turing.MultiTapeTM.Universal.NReachesIn d x t₂ p c := by
  have hstutter := nReachesIn_stutter_of_halted (d := d) (x := x) (k := t₂ - t₁) hhalt
  have hpath := nReachesIn_append h hstutter
  have heq : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_of_le ht
  exact heq ▸ hpath

/-- Nondeterministic distinguishing is monotone in the time bound. -/
theorem NDistinguishesAt.mono {C : Set (List Bool)} {t₁ t₂ : ℕ} {p x y : List Bool}
    (h : NDistinguishesAt C t₁ p x y) (ht : t₁ ≤ t₂) : NDistinguishesAt C t₂ p x y := by
  intro z hz
  let zy := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (z, y)
  have hz₁ := h z hz
  change NCondHaltsAt p zy t₁ ∧ (NCondAcceptsAt p zy t₁ ↔ z = x) at hz₁
  change NCondHaltsAt p zy t₂ ∧ (NCondAcceptsAt p zy t₂ ↔ z = x)
  rcases hz₁ with ⟨hhalt, hacc⟩
  cases p with
  | nil =>
      simp only [NCondHaltsAt] at hhalt
  | cons b p₀ =>
      cases b with
      | false =>
          change (∃ o, DescriptionMethod.condUniversalTMRunFor p₀ zy t₁ = some o) at hhalt
          change (DescriptionMethod.condUniversalTMRunFor p₀ zy t₁ = some [true] ↔ z = x) at hacc
          change (∃ o, DescriptionMethod.condUniversalTMRunFor p₀ zy t₂ = some o) ∧
            (DescriptionMethod.condUniversalTMRunFor p₀ zy t₂ = some [true] ↔ z = x)
          rcases hhalt with ⟨o, ho₁⟩
          have hmem₁ : o ∈ DescriptionMethod.condUniversalTMRunFor p₀ zy t₁ :=
            Option.mem_def.symm.mp ho₁
          have hmem₂ := DescriptionMethod.condUniversalTMRunFor_mono p₀ zy ht hmem₁
          have ho₂ : DescriptionMethod.condUniversalTMRunFor p₀ zy t₂ = some o :=
            Option.mem_def.mp hmem₂
          refine ⟨⟨o, ho₂⟩, ?_⟩
          have hacc' : (o = [true] ↔ z = x) := by simpa [ho₁] using hacc
          simpa [ho₂] using hacc'
      | true =>
          let q := DescriptionMethod.condUniversalTMProgram p₀ zy
          let d := Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit q)
          let inp := (Cslib.Encoding.dropDelimited q).map Turing.MultiTapeTM.Universal.eBit
          change NCondHaltsNdAt p₀ zy t₁ at hhalt
          change NCondAcceptsNdAt p₀ zy t₁ ↔ z = x at hacc
          change NCondHaltsNdAt p₀ zy t₂ ∧ (NCondAcceptsNdAt p₀ zy t₂ ↔ z = x)
          have hhalt₁ : ∀ c out,
              Turing.MultiTapeTM.Universal.NReachesIn d inp t₁
                (Turing.MultiTapeTM.Universal.init d, []) (c, out) → c.state = none := hhalt
          have hclock : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_of_le ht
          have hhalt₂ : ∀ c out,
              Turing.MultiTapeTM.Universal.NReachesIn d inp t₂
                (Turing.MultiTapeTM.Universal.init d, []) (c, out) → c.state = none := by
            intro c out hpath
            have hpath' : Turing.MultiTapeTM.Universal.NReachesIn d inp
                (t₁ + (t₂ - t₁)) (Turing.MultiTapeTM.Universal.init d, []) (c, out) := by
              rw [hclock]
              exact hpath
            obtain ⟨mid, hpre, hsuf⟩ := nReachesIn_split hpath'
            have hmid := hhalt₁ mid.1 mid.2 hpre
            have heq := nReachesIn_eq_of_halted hsuf hmid
            have hcfg : c = mid.1 := congrArg Prod.fst heq
            rw [hcfg]
            exact hmid
          have hacc₂ : (NCondAcceptsNdAt p₀ zy t₂ ↔ z = x) := by
            constructor
            · intro haccept
              rcases haccept with ⟨c, out, hpath, hstate, hout⟩
              have hpath' : Turing.MultiTapeTM.Universal.NReachesIn d inp
                  (t₁ + (t₂ - t₁)) (Turing.MultiTapeTM.Universal.init d, []) (c, out) := by
                rw [hclock]
                exact hpath
              obtain ⟨mid, hpre, hsuf⟩ := nReachesIn_split hpath'
              have hmid := hhalt₁ mid.1 mid.2 hpre
              have heq := nReachesIn_eq_of_halted hsuf hmid
              have houts : out = mid.2 := congrArg Prod.snd heq
              have hout' : mid.2.map (· != 0) = [true] := by
                rw [← houts]
                exact hout
              exact hacc.mp ⟨mid.1, mid.2, hpre, hmid, hout'⟩
            · intro hzx
              rcases hacc.mpr hzx with ⟨c, out, hpath, hstate, hout⟩
              exact ⟨c, out,
                nReachesIn_mono_of_halted hpath hstate ht,
                hstate, hout⟩
          exact ⟨hhalt₂, hacc₂⟩

/-- `CND^t(x | y)` is antitone in `t`. -/
theorem cndLenAt_antitone (x y : List Bool) : Antitone fun t => cndLenAt t x y := by
  intro t₁ t₂ ht
  unfold cndLenAt
  refine le_iInf₂ fun p hp => ?_
  exact iInf₂_le p (hp.mono ht)

/-- A program produces at most one string at a given time bound. -/
theorem NProducesAt.unique {t : ℕ} {p x x' y : List Bool} (h : NProducesAt t p x y)
    (h' : NProducesAt t p x' y) : x = x' := by
  cases p with
  | nil => exact False.elim h
  | cons b p₀ =>
    cases b with
    | false =>
      change DescriptionMethod.condUniversalTMRunFor p₀ y t = some x at h
      change DescriptionMethod.condUniversalTMRunFor p₀ y t = some x' at h'
      exact Option.some.inj (h.symm.trans h')
    | true =>
      change NProducesNdAt t p₀ x y at h
      change NProducesNdAt t p₀ x' y at h'
      rcases h with ⟨_, ⟨c, out, hreach, hhalt, hout⟩⟩
      have hout' := h'.1 c out hreach hhalt
      exact hout.symm.trans hout'

/-- A program with mode bit `false` distinguishes nondeterministically exactly when the program
without the bit distinguishes deterministically, at the same clock. -/
theorem nDistinguishesAt_false_cons_iff {C : Set (List Bool)} {t : ℕ} {p x y : List Bool} :
    NDistinguishesAt C t (false :: p) x y ↔
      DistinguishesWith DescriptionMethod.condUniversalTMRunFor C t p x y := by
  refine forall₂_congr fun z _ => ?_
  constructor
  · rintro ⟨⟨o, ho⟩, hacc⟩
    refine ⟨o, ho, ?_⟩
    simp only [NCondAcceptsAt] at hacc
    rwa [ho, Option.some_inj] at hacc
  · rintro ⟨o, ho, hacc⟩
    refine ⟨⟨o, ho⟩, ?_⟩
    simp only [NCondAcceptsAt]
    rwa [ho, Option.some_inj]

/-- `CND^t(x | y) ≤ CD^t(x | y) + 1` at the same time bound `t`. -/
theorem cndLenAt_le_cdLenAt_add_one (t : ℕ) (x y : List Bool) :
    cndLenAt t x y ≤ cdLenAt t x y + 1 := by
  rcases eq_or_ne (cdLenAt t x y) ⊤ with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
    have hlt : cdLenAt t x y < ((k + 1 : ℕ) : ℕ∞) := by
      rw [← hk]; exact_mod_cast Nat.lt_succ_self k
    simp only [cdLenAt, cdLenWith, iInf_lt_iff] at hlt
    obtain ⟨p, hp, hlen⟩ := hlt
    have hlen' : p.length ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hlen)
    calc cndLenAt t x y ≤ ((false :: p).length : ℕ∞) :=
          iInf₂_le (f := fun (p : List Bool)
            (_ : NDistinguishesAt {z | z.length = x.length} t p x y) => (p.length : ℕ∞))
            (false :: p) (nDistinguishesAt_false_cons_iff.mpr hp)
      _ = ((p.length + 1 : ℕ) : ℕ∞) := by simp
      _ ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_le_succ hlen'
      _ = cdLenAt t x y + 1 := by rw [← hk]; push_cast; rfl

/-- A program with mode bit `false` produces `x` exactly when the deterministic conditional run of
the program without the bit outputs `x`. -/
theorem nProducesAt_false_cons_iff {t : ℕ} {p x y : List Bool} :
    NProducesAt t (false :: p) x y ↔ x ∈ DescriptionMethod.condUniversalTMRunFor p y t :=
  Option.mem_def.symm

/-- `nK^t(x | y) ≤ K^t(x | y) + 1` at the same time bound `t`. -/
theorem nKAt_le_condTimeBoundedAt_add_one (t : ℕ) (x y : List Bool) :
    nKAt t x y ≤ condTimeBoundedAt t x y + 1 := by
  rcases eq_or_ne (condTimeBoundedAt t x y) ⊤ with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
    obtain ⟨p, hlen, hp⟩ := condTimeBoundedAt_le_natCast_iff.mp hk.ge
    rw [DescriptionMethod.condUniversalTM_runFor] at hp
    calc nKAt t x y ≤ ((false :: p).length : ℕ∞) :=
          iInf₂_le (f := fun (p : List Bool) (_ : NProducesAt t p x y) => (p.length : ℕ∞))
            (false :: p) (nProducesAt_false_cons_iff.mpr hp)
      _ = ((p.length + 1 : ℕ) : ℕ∞) := by simp
      _ ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_le_succ hlen
      _ = condTimeBoundedAt t x y + 1 := by rw [← hk]; push_cast; rfl

end Cslib.Kolmogorov
