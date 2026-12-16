/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Computability.Kolmogorov.Conditional

/-!
# Clocked nondeterministic runs of universal descriptions

The nondeterministic step relation of a universal description is extended to a total relation
in which halted configurations stutter and configurations without a matching transition halt.
Conditional acceptance of a program is defined with a mode bit: on `false :: p₀` the program
`p₀` runs under the deterministic first-match semantics, on `true :: p₀` under the total
nondeterministic step relation; both branches count steps of the described machine.

Left-to-right deduplication of keys turns a transition table into one with distinct keys, on which
the nondeterministic and the deterministic semantics agree.

## Main definitions

* `Turing.MultiTapeTM.Universal.NStepTotal`, `Turing.MultiTapeTM.Universal.NReachesIn`: total
  nondeterministic step and `t`-step reachability.
* `Cslib.Kolmogorov.NCondAcceptsNdAt`, `Cslib.Kolmogorov.NCondHaltsNdAt`: nondeterministic
  conditional acceptance and halting on all paths.
* `Cslib.Kolmogorov.NCondAcceptsAt`, `Cslib.Kolmogorov.NCondHaltsAt`: the same with a mode bit.
* `Turing.MultiTapeTM.Universal.dedupTable`, `Turing.MultiTapeTM.Universal.Desc.dedupKeys`: key
  deduplication.

## Main results

* `Turing.MultiTapeTM.Universal.nStepTotal_stepOut`: deterministic steps are nondeterministic
  steps.
* `Cslib.Kolmogorov.nCondAcceptsNdAt_of_condUniversalTMRunFor`,
  `Cslib.Kolmogorov.NCondAcceptsAt.mono`.
* `Turing.MultiTapeTM.Universal.nStepTotal_iff_stepOut_of_nodup`: with distinct keys the total
  nondeterministic step is the deterministic step.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal

/-- The total nondeterministic step: halted configurations stutter; a running configuration takes
any matching transition if one exists, and halts otherwise. -/
def NStepTotal (d : Desc) (x : List ℕ) (p p' : SCfg × List ℕ) : Prop :=
  match p.1.state with
  | none => p' = p
  | some q =>
      if ∃ e ∈ d.table, e.1 = p.1.key x q then
        NStep d x p p'
      else
        p' = ({ p.1 with state := none }, p.2)

/-- `t`-step reachability under the total nondeterministic step. -/
inductive NReachesIn (d : Desc) (x : List ℕ) : ℕ → SCfg × List ℕ → SCfg × List ℕ → Prop
  | zero (p) : NReachesIn d x 0 p p
  | succ {t p₁ p₂ p₃} :
      NStepTotal d x p₁ p₂ → NReachesIn d x t p₂ p₃ → NReachesIn d x (t + 1) p₁ p₃

/-- Every deterministic output-accumulating step is a total nondeterministic step. -/
theorem nStepTotal_stepOut (d : Desc) (x : List ℕ) (p : SCfg × List ℕ) :
    NStepTotal d x p (stepOut d x p) := by
  rcases p with ⟨c, out⟩
  cases hstate : c.state with
  | none =>
      rw [stepOut_of_state_eq_none hstate out]
      simp [NStepTotal, hstate]
  | some q =>
      cases hfind : d.table.find? (·.1 = c.key x q) with
      | none =>
          have hno : ¬ ∃ e ∈ d.table, e.1 = c.key x q := by
            rintro ⟨e, he, hk⟩
            have hsome : (d.table.find? (·.1 = c.key x q)).isSome := by
              apply List.find?_isSome.mpr
              exact ⟨e, he, by simp [hk]⟩
            simp [hfind] at hsome
          simp [NStepTotal, hstate, hno, stepOut, step, hfind]
      | some e =>
          have he : e ∈ d.table := List.mem_of_find?_eq_some hfind
          have hk : e.1 = c.key x q := by
            simpa only [decide_eq_true_eq] using List.find?_some hfind
          have hmatch : ∃ e ∈ d.table, e.1 = c.key x q := ⟨e, he, hk⟩
          simp only [NStepTotal, hstate, ite_eq_left hmatch]
          exact ⟨q, hstate, e, he, hk, by simp [stepOut, step, hstate, hfind]⟩

private theorem mono_halted_stutter {d : Desc} {x : List ℕ} {c : SCfg × List ℕ}
    (hhalt : c.1.state = none) (n : ℕ) : NReachesIn d x n c c := by
  induction n with
  | zero => exact NReachesIn.zero c
  | succ n ih =>
      exact NReachesIn.succ (p₁ := c) (p₂ := c) (p₃ := c)
        (by simp [NStepTotal, hhalt]) ih

private theorem mono_halted_trans {d : Desc} {x : List ℕ} {n m : ℕ}
    {p q r : SCfg × List ℕ} (h₁ : NReachesIn d x n p q) (h₂ : NReachesIn d x m q r) :
    NReachesIn d x (n + m) p r := by
  induction h₁ with
  | zero p => simpa using h₂
  | @succ n p₁ p₂ p₃ hstep hrest ih =>
      have htail := ih h₂
      convert NReachesIn.succ hstep htail using 1
      omega

/-- A path ending in a halted configuration can be extended to any longer length with the same
endpoint. -/
theorem NReachesIn.mono_halted {d : Desc} {x : List ℕ} {t₁ t₂ : ℕ}
    {p c : SCfg × List ℕ} (h : NReachesIn d x t₁ p c) (hhalt : c.1.state = none)
    (ht : t₁ ≤ t₂) : NReachesIn d x t₂ p c := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ht
  subst t₂
  have hpad : NReachesIn d x n c c := mono_halted_stutter (d := d) (x := x) hhalt n
  exact mono_halted_trans h hpad

/-- The deterministic run of `t` steps is a `t`-step nondeterministic path. -/
theorem NReachesIn.of_stepOut_iterate (d : Desc) (x : List ℕ) (t : ℕ) (p : SCfg × List ℕ) :
    NReachesIn d x t p ((stepOut d x)^[t] p) := by
  induction t generalizing p with
  | zero =>
      exact NReachesIn.zero p
  | succ t ih =>
      rw [Function.iterate_succ_apply]
      exact NReachesIn.succ (nStepTotal_stepOut d x p) (ih (stepOut d x p))

/-- Left-to-right key deduplication: keep the first entry for each key. -/
def dedupTable : List (Key × Act) → List (Key × Act)
  | [] => []
  | e :: es => e :: dedupTable (es.filter (fun e' => decide (e'.1 ≠ e.1)))
termination_by tbl => tbl.length
decreasing_by
  simp only [List.length_cons, List.length_unattach]
  exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_attach)

/-- The description with its transition table deduplicated by keys. -/
def Desc.dedupKeys (d : Desc) : Desc :=
  { d with table := dedupTable d.table }

/-- Deduplication preserves first-match lookup. -/
theorem find?_dedupTable (tbl : List (Key × Act)) (k : Key) :
    (dedupTable tbl).find? (·.1 = k) = tbl.find? (·.1 = k) := by
  induction tbl using dedupTable.induct with
  | case1 => simp [dedupTable]
  | case2 e es ih =>
      have hfil :
          (List.filter (fun x : {x // x ∈ es} => decide (x.val.1 ≠ e.1)) es.attach).unattach =
            es.filter (fun e' => decide (e'.1 ≠ e.1)) := by
        rw [List.unattach_filter
          (f := fun x : {x // x ∈ es} => decide (x.val.1 ≠ e.1))
          (g := fun e' : Key × Act => decide (e'.1 ≠ e.1))
          (hf := by intro x hx; rfl)]
        simp
      have ih' : (dedupTable (es.filter (fun e' => decide (e'.1 ≠ e.1)))).find?
          (·.1 = k) = (es.filter (fun e' => decide (e'.1 ≠ e.1))).find? (·.1 = k) := by
        simpa only [hfil] using ih
      by_cases h : e.1 = k
      · simp [dedupTable, h]
      · rw [dedupTable]
        change (e :: dedupTable (es.filter (fun e' => decide (e'.1 ≠ e.1)))).find?
            (·.1 = k) = (e :: es).find? (·.1 = k)
        rw [List.find?_cons_of_neg (by simp [h])]
        rw [List.find?_cons_of_neg (by simp [h])]
        rw [ih']
        rw [List.find?_filter]
        apply List.find?_congr rfl
        intro e' he'
        by_cases h' : e'.1 = k
        · have hne : k ≠ e.1 := fun hk => h (hk.symm)
          simp [h', hne]
        · simp [h']

private theorem nodup_keys_dedupTable_sublist (tbl : List (Key × Act)) :
    (dedupTable tbl).Sublist tbl := by
  induction tbl using dedupTable.induct with
  | case1 => simp [dedupTable]
  | case2 e es ih =>
      have hf : (List.filter (fun x => decide (x.val.1 ≠ e.1)) es.attach).unattach =
          es.filter (fun e' => decide (e'.1 ≠ e.1)) := by
        rw [List.filter_attach (l := es) (p := fun a : Key × Act => decide (a.1 ≠ e.1))]
        simp only [List.unattach, List.map_map, Function.comp_def, Subtype.map, id]
        change (es.filter (fun e' => decide (e'.1 ≠ e.1))).attach.unattach = _
        rw [List.unattach_attach]
      rw [hf] at ih
      have h := ih.trans List.filter_sublist
      simpa only [dedupTable] using List.Sublist.cons_cons e h

/-- A deduplicated table has distinct keys. -/
theorem nodup_keys_dedupTable (tbl : List (Key × Act)) :
    ((dedupTable tbl).map Prod.fst).Nodup := by
  induction tbl using dedupTable.induct with
  | case1 => simp [dedupTable]
  | case2 e es ih =>
      have hf : (List.filter (fun x => decide (x.val.1 ≠ e.1)) es.attach).unattach =
          es.filter (fun e' => decide (e'.1 ≠ e.1)) := by
        rw [List.filter_attach (l := es) (p := fun a : Key × Act => decide (a.1 ≠ e.1))]
        simp only [List.unattach, List.map_map, Function.comp_def, Subtype.map, id]
        change (es.filter (fun e' => decide (e'.1 ≠ e.1))).attach.unattach = _
        rw [List.unattach_attach]
      rw [hf] at ih
      rw [dedupTable, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      have hsub : e' ∈ es.filter (fun e' => decide (e'.1 ≠ e.1)) :=
        (nodup_keys_dedupTable_sublist _).subset he'
      have hdec := (List.mem_filter.mp hsub).2
      exact (of_decide_eq_true hdec) heq

/-- Deduplication does not increase the length of the canonical encoding. -/
theorem length_eDesc_dedupKeys_le (d : Desc) :
    (eDesc d.dedupKeys).length ≤ (eDesc d).length := by
  have hsub : (dedupTable d.table).Sublist d.table := by
    have aux : ∀ n : ℕ, ∀ tbl : List (Key × Act), tbl.length < n →
        (dedupTable tbl).Sublist tbl := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro tbl hlt
        cases tbl with
        | nil => simp [dedupTable]
        | cons e es =>
            simp only [dedupTable]
            apply List.Sublist.cons_cons
            have hlen : (es.filter (fun e' => decide (e'.1 ≠ e.1))).length < (e :: es).length := by
              have hfilter := List.length_filter_le (fun e' => decide (e'.1 ≠ e.1)) es
              simp only [List.length_cons]
              omega
            exact (ih _ hlt _ hlen).trans List.filter_sublist
    exact aux (d.table.length + 1) d.table (by omega)
  have htable := length_encList_sublist (encProd eKey eAct) hsub
  rw [eDesc_apply, eDesc_apply, Desc.dedupKeys, eDescFields]
  simp only [Cslib.Encoding.length_encProd]
  omega

/-- With distinct keys, the total nondeterministic step is the deterministic step. -/
theorem nStepTotal_iff_stepOut_of_nodup {d : Desc}
    (hnodup : (d.table.map Prod.fst).Nodup) (x : List ℕ) (p p' : SCfg × List ℕ) :
    NStepTotal d x p p' ↔ p' = stepOut d x p := by
  constructor
  · intro h
    cases hstate : p.1.state with
    | none =>
        have hp : p' = p := by simpa [NStepTotal, hstate] using h
        rw [stepOut_of_state_eq_none hstate p.2]
        exact hp
    | some q =>
        by_cases hmatch : ∃ e ∈ d.table, e.1 = p.1.key x q
        · have hstep : NStep d x p p' := by
            simpa [NStepTotal, hstate, hmatch] using h
          rcases hstep with ⟨q', hq', e, he, hekey, hp'⟩
          have hq : q' = q := Option.some.inj (hstate.symm.trans hq') |>.symm
          subst q'
          obtain ⟨e₀, hfind⟩ :
              ∃ e₀, d.table.find? (·.1 = p.1.key x q) = some e₀ := by
            cases hf : d.table.find? (·.1 = p.1.key x q) with
            | none =>
                have hbad := (List.find?_eq_none.mp hf) e he
                simp [hekey] at hbad
            | some e₀ => exact ⟨e₀, rfl⟩
          have he₀ : e₀ ∈ d.table := List.mem_of_find?_eq_some hfind
          have he₀key : e₀.1 = p.1.key x q := by
            simpa using List.find?_some hfind
          have he₀eq : e₀ = e :=
            List.inj_on_of_nodup_map hnodup he₀ he (he₀key.trans hekey.symm)
          rw [hp']
          simp [stepOut, step, hstate, hfind, he₀eq]
        · have hp' : p' = ({ p.1 with state := none }, p.2) := by
            simpa [NStepTotal, hstate, hmatch] using h
          have hfind : d.table.find? (·.1 = p.1.key x q) = none := by
            cases hf : d.table.find? (·.1 = p.1.key x q) with
            | none => exact rfl
            | some e =>
                exfalso
                apply hmatch
                exact ⟨e, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
          rw [hp']
          simp [stepOut, step, hstate, hfind]
  · intro h
    subst p'
    cases hstate : p.1.state with
    | none =>
        simp [NStepTotal, hstate, stepOut_of_state_eq_none hstate p.2]
    | some q =>
        cases hfind : d.table.find? (·.1 = p.1.key x q) with
        | none =>
            have hnomatch : ¬ ∃ e ∈ d.table, e.1 = p.1.key x q := by
              rintro ⟨e, he, hekey⟩
              have hbad := (List.find?_eq_none.mp hfind) e he
              simp [hekey] at hbad
            simp [NStepTotal, hstate, hnomatch, stepOut, step, hfind]
        | some e =>
            have he : e ∈ d.table := List.mem_of_find?_eq_some hfind
            have hekey : e.1 = p.1.key x q := by
              simpa using List.find?_some hfind
            have hmatch : ∃ e ∈ d.table, e.1 = p.1.key x q := ⟨e, he, hekey⟩
            have hstep : NStep d x p (stepOut d x p) :=
              ⟨q, hstate, e, he, hekey, by simp [stepOut, step, hstate, hfind]⟩
            simpa [NStepTotal, hstate, hmatch] using hstep

end Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- Nondeterministic conditional acceptance: some `t`-step path of the described machine on the
conditional input of `p` and `z` ends halted with output `[true]`. -/
def NCondAcceptsNdAt (p z : List Bool) (t : ℕ) : Prop :=
  let q := DescriptionMethod.condUniversalTMProgram p z
  let d := Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit q)
  ∃ c out, Turing.MultiTapeTM.Universal.NReachesIn d
      ((Cslib.Encoding.dropDelimited q).map Turing.MultiTapeTM.Universal.eBit) t
      (Turing.MultiTapeTM.Universal.init d, []) (c, out) ∧
    c.state = none ∧ out.map (· != 0) = [true]

/-- Nondeterministic conditional halting: every `t`-step path of the described machine on the
conditional input of `p` and `z` ends halted. -/
def NCondHaltsNdAt (p z : List Bool) (t : ℕ) : Prop :=
  let q := DescriptionMethod.condUniversalTMProgram p z
  let d := Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit q)
  ∀ c out, Turing.MultiTapeTM.Universal.NReachesIn d
      ((Cslib.Encoding.dropDelimited q).map Turing.MultiTapeTM.Universal.eBit) t
      (Turing.MultiTapeTM.Universal.init d, []) (c, out) → c.state = none

/-- Conditional acceptance within `t` steps with a mode bit: `false :: p₀` accepts when the
deterministic conditional run of `p₀` outputs `[true]`, `true :: p₀` accepts nondeterministically,
and the empty program accepts nothing. -/
def NCondAcceptsAt (p z : List Bool) (t : ℕ) : Prop :=
  match p with
  | [] => False
  | false :: p₀ => DescriptionMethod.condUniversalTMRunFor p₀ z t = some [true]
  | true :: p₀ => NCondAcceptsNdAt p₀ z t

/-- Conditional halting within `t` steps with a mode bit: `false :: p₀` halts when the
deterministic conditional run of `p₀` halts, `true :: p₀` when every nondeterministic path halts,
and the empty program never halts. -/
def NCondHaltsAt (p z : List Bool) (t : ℕ) : Prop :=
  match p with
  | [] => False
  | false :: p₀ => ∃ o, DescriptionMethod.condUniversalTMRunFor p₀ z t = some o
  | true :: p₀ => NCondHaltsNdAt p₀ z t

/-- A deterministic conditional run accepting within `t` steps is a nondeterministic accepting
path. -/
theorem nCondAcceptsNdAt_of_condUniversalTMRunFor {p z : List Bool} {t : ℕ}
    (h : DescriptionMethod.condUniversalTMRunFor p z t = some [true]) :
    NCondAcceptsNdAt p z t := by
  let q := DescriptionMethod.condUniversalTMProgram p z
  let d := Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit q)
  let inp := (Cslib.Encoding.dropDelimited q).map Turing.MultiTapeTM.Universal.eBit
  have hmem : [true] ∈ DescriptionMethod.universalTMRunFor q t := by
    simpa [DescriptionMethod.condUniversalTMRunFor, q] using h
  obtain ⟨out, hsim, hout⟩ := DescriptionMethod.mem_universalTMRunFor_iff.mp hmem
  let c := (Turing.MultiTapeTM.Universal.stepOut d inp)^[t]
    (Turing.MultiTapeTM.Universal.init d, [])
  have hsim' : Turing.MultiTapeTM.Universal.simulate d inp t = (out, true) := by
    simpa [d, inp] using hsim
  have hsim'' : (c.2, c.1.state.isNone) = (out, true) := by
    simpa [Turing.MultiTapeTM.Universal.simulate, c] using hsim'
  have hout' : c.2 = out := congrArg Prod.fst hsim''
  have hstate : c.1.state = none :=
    Option.isNone_iff_eq_none.mp (congrArg Prod.snd hsim'')
  have hc : c = (c.1, out) := Prod.ext rfl hout'
  change ∃ c' out', Turing.MultiTapeTM.Universal.NReachesIn d inp t
      (Turing.MultiTapeTM.Universal.init d, []) (c', out') ∧
    c'.state = none ∧ out'.map (· != 0) = [true]
  refine ⟨c.1, out, ?_, hstate, hout⟩
  rw [← hc]
  exact Turing.MultiTapeTM.Universal.NReachesIn.of_stepOut_iterate d inp t
    (Turing.MultiTapeTM.Universal.init d, [])

/-- Conditional acceptance with a mode bit is monotone in the time bound. -/
theorem NCondAcceptsAt.mono {p z : List Bool} {t₁ t₂ : ℕ} (h : NCondAcceptsAt p z t₁)
    (ht : t₁ ≤ t₂) : NCondAcceptsAt p z t₂ := by
  cases p with
  | nil => simp [NCondAcceptsAt] at h
  | cons b p₀ =>
      cases b with
      | false =>
          change DescriptionMethod.condUniversalTMRunFor p₀ z t₁ = some [true] at h
          change DescriptionMethod.condUniversalTMRunFor p₀ z t₂ = some [true]
          have hm : [true] ∈ DescriptionMethod.condUniversalTMRunFor p₀ z t₁ := by
            simpa using h
          have hm' := DescriptionMethod.condUniversalTMRunFor_mono p₀ z ht hm
          simpa using hm'
      | true =>
          change NCondAcceptsNdAt p₀ z t₁ at h
          change NCondAcceptsNdAt p₀ z t₂
          rcases h with ⟨c, out, hpath, hhalt, hout⟩
          exact ⟨c, out, Turing.MultiTapeTM.Universal.NReachesIn.mono_halted
            hpath hhalt ht, hhalt, hout⟩

end Cslib.Kolmogorov
