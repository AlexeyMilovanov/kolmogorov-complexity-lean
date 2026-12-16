/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Generator.Distinguisher
public import KolmogorovFrontier.RandomStringsOracle.Generator.FamilyOracle
public import KolmogorovFrontier.RandomStringsOracle.PCP.Summary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# `NEXP ⊆ BPP_tt^{R_K}`

Every problem in `NEXP` is decided with bounded error by a randomized polynomial-time procedure
with nonadaptive access to the set of random strings of prefix-free Kolmogorov complexity
(Hirahara, ECCC TR20-050, Corollary 6.5).

## Main results

* `Cslib.Complexity.KeyEnumeration.positiveLabelSuccinct3SAT_mem_BPPTruthTable`: the general
  form, for any oracle that learns the honest proof (TR20-050, Theorem 6.3).
* `Cslib.Complexity.NEXP_subset_BPPTruthTable_randomStrings`.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Turing.MultiTapeTM

variable {g : List Bool → Bool}

/-- The number of coins of the combined procedure of node 8.2: the coins of the enumeration and
the coins of the verifier with the error exponent `E.errExp ℓ`, at `ℓ = lam |x|`. -/
noncomputable def OraclePCP.keyedCoins (V : OraclePCP g) (E : KeyEnumeration)
    (x : Succinct3CNFInstance) : ℕ :=
  E.coins (V.lam.eval (encSuccinct3CNF x).length) +
    V.coins (x, E.errExp (V.lam.eval (encSuccinct3CNF x).length))

open Classical in
/-- The decision of the combined procedure of node 8.2 with the family oracle `B₁`, on the coins
`e` of the enumeration and `ρ` of the verifier: the instance has a positive number of label bits
and, for some enumerated key, the verifier accepts the oracle that the family oracle defines for
this key. -/
noncomputable def OraclePCP.keyedAccept (V : OraclePCP g) (E : KeyEnumeration)
    (B₁ : Set (List Bool)) (x : Succinct3CNFInstance) (e ρ : List Bool) : Bool :=
  decide (0 < x.labelBits) &&
    (E.keys (V.lam.eval (encSuccinct3CNF x).length, e)).any fun c =>
      V.verifier.run {w | encProd encBits encBits (c, w) ∈ B₁}
        ((x, E.errExp (V.lam.eval (encSuccinct3CNF x).length)), ρ)

/-- The number of coins of the combined procedure is computable in polynomial time from the
instance, in unary. -/
theorem OraclePCP.computableInPolyTime_keyedCoins (V : OraclePCP g) (E : KeyEnumeration) :
    ComputableInPolyTime (V.keyedCoins E) encSuccinct3CNF encUnary := by
  have hlen : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => (encSuccinct3CNF x).length)
      encSuccinct3CNF encUnary := ComputableInPolyTime.encoding_length encSuccinct3CNF
  have hlam : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => V.lam.eval (encSuccinct3CNF x).length)
      encSuccinct3CNF encUnary := (ComputableInPolyTime.unary_eval V.lam).comp hlen
  have hEnumCoins : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => E.coins (V.lam.eval (encSuccinct3CNF x).length))
      encSuccinct3CNF encUnary := E.coins_polyTime.comp hlam
  have hErrExp : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => E.errExp (V.lam.eval (encSuccinct3CNF x).length))
      encSuccinct3CNF encUnary := by
    change ComputableInPolyTime
      (fun x : Succinct3CNFInstance =>
        (E.keyBound.eval (V.lam.eval (encSuccinct3CNF x).length)).size + 3)
      encSuccinct3CNF encUnary
    exact (ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.unary_eval E.keyBound).comp hlam))).unary_add'
          (ComputableInPolyTime.const 3)
  have hVerifierInput : ComputableInPolyTime
      (fun x : Succinct3CNFInstance =>
        (x, E.errExp (V.lam.eval (encSuccinct3CNF x).length)))
      encSuccinct3CNF (encProd encSuccinct3CNF encUnary) :=
    ComputableInPolyTime.id'.prod hErrExp
  have hVerifierCoins : ComputableInPolyTime
      (fun x : Succinct3CNFInstance =>
        V.coins (x, E.errExp (V.lam.eval (encSuccinct3CNF x).length)))
      encSuccinct3CNF encUnary := V.coins_polyTime.comp hVerifierInput
  exact hEnumCoins.unary_add' hVerifierCoins

/-- Node 8.2 (the procedure). The combined decision is computed by one nonadaptive procedure
with access to the family oracle. -/
theorem OraclePCP.exists_keyedVerifier (V : OraclePCP g) (E : KeyEnumeration) :
    ∃ P₁ : NonadaptiveProc (encProd encSuccinct3CNF encBits) encBool,
      ∀ (B₁ : Set (List Bool)) (x : Succinct3CNFInstance) (r : List Bool),
        r.length = V.keyedCoins E x →
        P₁.run B₁ (x, r) =
          V.keyedAccept E B₁ x (r.take (E.coins (V.lam.eval (encSuccinct3CNF x).length)))
            (r.drop (E.coins (V.lam.eval (encSuccinct3CNF x).length))) := by
  classical
  let Input := Succinct3CNFInstance × List Bool
  let inputEnc := encProd encSuccinct3CNF encBits
  let verifierInput := (Succinct3CNFInstance × ℕ) × List Bool
  let verifierInputEnc := encProd (encProd encSuccinct3CNF encUnary) encBits
  let ell : Input → ℕ := fun p => V.lam.eval (encSuccinct3CNF p.1).length
  have hell : ComputableInPolyTime ell inputEnc encUnary := by
    dsimp [ell, Input, inputEnc]
    exact (ComputableInPolyTime.unary_eval V.lam).comp
      ((ComputableInPolyTime.encoding_length encSuccinct3CNF).comp
        (ComputableInPolyTime.fst encSuccinct3CNF encBits))
  let enumCoins : Input → ℕ := fun p => E.coins (ell p)
  have hEnumCoins : ComputableInPolyTime enumCoins inputEnc encUnary :=
    E.coins_polyTime.comp hell
  let enumRandomness : Input → List Bool := fun p => p.2.take (enumCoins p)
  have hEnumRandomness : ComputableInPolyTime enumRandomness inputEnc encBits := by
    dsimp [enumRandomness, Input, inputEnc]
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.snd encSuccinct3CNF encBits) hEnumCoins
  let keys : Input → List (List Bool) := fun p => E.keys (ell p, enumRandomness p)
  have hkeys : ComputableInPolyTime keys inputEnc (encList encBits) := by
    dsimp [keys, Input, inputEnc]
    exact E.keys_polyTime.comp (hell.prod hEnumRandomness)
  let keyError : Input → ℕ := fun p => E.errExp (ell p)
  have hkeyError : ComputableInPolyTime keyError inputEnc encUnary := by
    dsimp [keyError]
    have hbound : ComputableInPolyTime (fun p : Input => E.keyBound.eval (ell p))
        inputEnc encUnary := (ComputableInPolyTime.unary_eval E.keyBound).comp hell
    have hsize : ComputableInPolyTime (fun p : Input => (E.keyBound.eval (ell p)).size)
        inputEnc encUnary :=
      ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp hbound)
    simpa only [KeyEnumeration.errExp] using
      (ComputableInPolyTime.unary_add' hsize (ComputableInPolyTime.const 3))
  let verifierInputOf : Input → verifierInput := fun p =>
    ((p.1, keyError p), p.2.drop (enumCoins p))
  have hverifierInputOf : ComputableInPolyTime verifierInputOf inputEnc verifierInputEnc := by
    dsimp [verifierInputOf, Input, inputEnc, verifierInput, verifierInputEnc]
    exact ((ComputableInPolyTime.fst encSuccinct3CNF encBits).prod hkeyError).prod
      (ComputableInPolyTime.bitsDropWithInput
        (ComputableInPolyTime.snd encSuccinct3CNF encBits) hEnumCoins)
  let keyedInputEnc := encProd inputEnc encBits
  let keyedQueryInputEnc := encProd keyedInputEnc encUnary
  have hQueryInstance : ComputableInPolyTime
      (fun p : ((Input × List Bool) × ℕ) => p.1.1) keyedQueryInputEnc inputEnc := by
    dsimp [keyedInputEnc, keyedQueryInputEnc, Input, inputEnc]
    exact (ComputableInPolyTime.fst inputEnc encBits).comp
      (ComputableInPolyTime.fst (encProd inputEnc encBits) encUnary)
  have hQueryKey : ComputableInPolyTime
      (fun p : ((Input × List Bool) × ℕ) => p.1.2) keyedQueryInputEnc encBits := by
    dsimp [keyedInputEnc, keyedQueryInputEnc, Input, inputEnc]
    exact (ComputableInPolyTime.snd inputEnc encBits).comp
      (ComputableInPolyTime.fst (encProd inputEnc encBits) encUnary)
  have hQueryIndex : ComputableInPolyTime
      (fun p : ((Input × List Bool) × ℕ) => p.2) keyedQueryInputEnc encUnary := by
    dsimp [keyedInputEnc, keyedQueryInputEnc, Input, inputEnc]
    exact ComputableInPolyTime.snd (encProd inputEnc encBits) encUnary
  have hVerifierQueryInput : ComputableInPolyTime
      (fun p : ((Input × List Bool) × ℕ) => (verifierInputOf p.1.1, p.2))
      keyedQueryInputEnc
      (encProd (encProd (encProd encSuccinct3CNF encUnary) encBits) encUnary) := by
    dsimp [keyedInputEnc, keyedQueryInputEnc, Input, inputEnc, verifierInputEnc]
    exact (hverifierInputOf.comp hQueryInstance).prod hQueryIndex
  have hCombineInput : ComputableInPolyTime
      (fun p : ((Input × List Bool) × List Bool) =>
        (verifierInputOf p.1.1, p.2))
      (encProd (encProd inputEnc encBits) encBits)
      (encProd verifierInputEnc encBits) := by
    dsimp [Input, inputEnc, verifierInputEnc]
    exact (hverifierInputOf.comp
      ((ComputableInPolyTime.fst inputEnc encBits).comp
        (ComputableInPolyTime.fst (encProd inputEnc encBits) encBits))).prod
      (ComputableInPolyTime.snd (encProd inputEnc encBits) encBits)
  have hEncodeQuery : ComputableInPolyTime
      (fun p : List Bool × List Bool => encProd encBits encBits p)
      (encProd encBits encBits) encBits := by
    fun_prop
  let W : NonadaptiveProc keyedInputEnc encBool := {
    count := fun p => V.verifier.count (verifierInputOf p.1)
    query := fun p => encProd encBits encBits
      (p.1.2, V.verifier.query (verifierInputOf p.1.1, p.2))
    combine := fun p => V.verifier.combine (verifierInputOf p.1.1, p.2)
    count_polyTime := by
      dsimp [Input, inputEnc, verifierInput, verifierInputEnc, keyedInputEnc]
      exact V.verifier.count_polyTime.comp (hverifierInputOf.comp
        (ComputableInPolyTime.fst inputEnc encBits))
    query_polyTime := by
      dsimp [Input, inputEnc, verifierInput, verifierInputEnc, keyedInputEnc,
        keyedQueryInputEnc]
      exact hEncodeQuery.comp
        (hQueryKey.prod (V.verifier.query_polyTime.comp hVerifierQueryInput))
    combine_polyTime := by
      dsimp [Input, inputEnc, verifierInput, verifierInputEnc, keyedInputEnc]
      exact V.verifier.combine_polyTime.comp hCombineInput
  }
  obtain ⟨Q, hQ⟩ := NonadaptiveProc.exists_map_list_bool hkeys W
  let combine : Input × List Bool → Bool := fun p =>
    decide (0 < p.1.1.labelBits) && p.2.any id
  have hcombine : ComputableInPolyTime combine (encProd inputEnc encBits) encBool := by
    dsimp [combine, Input, inputEnc]
    fun_prop
  obtain ⟨P₁, hP₁⟩ := Q.exists_map_with hcombine
  refine ⟨P₁, ?_⟩
  intro B₁ x r hr
  rw [hP₁ B₁ (x, r), hQ B₁ (x, r)]
  simp only [combine, Input, inputEnc, ell, enumCoins, enumRandomness, keys,
    OraclePCP.keyedAccept, List.any_map, Function.comp_def]
  congr 1

open Classical in
/-- Node 8.2 (completeness). On a satisfiable instance with a positive number of label bits the
combined procedure with the family oracle of a successful key enumeration accepts on at least
`7/8` of the coin words. -/
theorem OraclePCP.card_keyedAccept_of_mem (V : OraclePCP g) {D : Set (List Bool)}
    (E : KeyEnumeration) (hE : ∀ ℓ : ℕ, E.Succeeds D fun x : BitString ℓ => g (List.ofFn x))
    {x : Succinct3CNFInstance} (hx : x ∈ Succinct3SAT) (hL : 0 < x.labelBits) :
    7 * 2 ^ V.keyedCoins E x ≤
      8 * (Finset.univ.filter fun r : BitString (V.keyedCoins E x) =>
        V.keyedAccept E (E.familyOracle D) x
          ((List.ofFn r).take (E.coins (V.lam.eval (encSuccinct3CNF x).length)))
          ((List.ofFn r).drop (E.coins (V.lam.eval (encSuccinct3CNF x).length))) = true).card := by
  let ℓ := V.lam.eval (encSuccinct3CNF x).length
  let m₁ := E.coins ℓ
  let m₂ := V.coins (x, E.errExp ℓ)
  let good : BitString m₁ → Prop := fun e =>
    ∃ c ∈ E.keys (ℓ, List.ofFn e),
      ∀ z : BitString ℓ, E.proc.run D (ℓ, List.ofFn z, c) = g (List.ofFn z)
  let _ : DecidablePred good := fun e => Classical.propDecidable (good e)
  let accepts : List Bool → List Bool → Prop := fun e ρ =>
    V.keyedAccept E (E.familyOracle D) x e ρ = true
  have hgood : 7 * 2 ^ m₁ ≤ 8 * (Finset.univ.filter good).card := by
    simpa [good, m₁, KeyEnumeration.Succeeds] using hE ℓ
  have haccept : ∀ e : BitString m₁, good e →
      2 ^ m₂ ≤ (Finset.univ.filter fun ρ : BitString m₂ =>
        V.keyedAccept E (E.familyOracle D) x (List.ofFn e) (List.ofFn ρ) = true).card := by
    intro e he
    obtain ⟨c, hc, hcomp⟩ := he
    let Bc : Set (List Bool) := {w | encProd encBits encBits (c, w) ∈ E.familyOracle D}
    have hcomplete := V.complete x (E.errExp ℓ) Bc hx hL (by
      intro w hw
      exact E.mem_familyOracle_iff_of_forall (D := D) (g := g) (ℓ := ℓ)
        (c := c) hcomp hw)
    have hAll : ∀ ρ : BitString m₂,
        V.keyedAccept E (E.familyOracle D) x (List.ofFn e) (List.ofFn ρ) = true := by
      intro ρ
      simp only [OraclePCP.keyedAccept, decide_eq_true hL, Bool.true_and,
        List.any_eq_true]
      exact ⟨c, hc, hcomplete ρ⟩
    have hfilter : (Finset.univ.filter fun ρ : BitString m₂ =>
        V.keyedAccept E (E.familyOracle D) x (List.ofFn e) (List.ofFn ρ) = true) =
          Finset.univ := by
      ext ρ
      simp [hAll ρ]
    rw [hfilter]
    simp
  have hcombined : (Finset.univ.filter good).card * 2 ^ m₂ ≤
      (Finset.univ.filter fun r : BitString (m₁ + m₂) =>
        V.keyedAccept E (E.familyOracle D) x
          ((List.ofFn r).take m₁) ((List.ofFn r).drop m₁) = true).card := by
    have hG : (Finset.univ.filter good).card ≤ (Finset.univ.filter good).card := le_rfl
    have h := card_filter_append_ge (G := good) (P := accepts)
      (a := (Finset.univ.filter good).card) (b := 2 ^ m₂) hG
      (by simpa [accepts] using haccept)
    simpa [accepts] using h
  have hfinal : 7 * 2 ^ (m₁ + m₂) ≤
      8 * (Finset.univ.filter fun r : BitString (m₁ + m₂) =>
        V.keyedAccept E (E.familyOracle D) x
          ((List.ofFn r).take m₁) ((List.ofFn r).drop m₁) = true).card := by
    calc
      7 * 2 ^ (m₁ + m₂) = (7 * 2 ^ m₁) * 2 ^ m₂ := by rw [pow_add]; ring
      _ ≤ (8 * (Finset.univ.filter good).card) * 2 ^ m₂ := Nat.mul_le_mul_right _ hgood
      _ = 8 * ((Finset.univ.filter good).card * 2 ^ m₂) := by ring
      _ ≤ 8 * (Finset.univ.filter fun r : BitString (m₁ + m₂) =>
          V.keyedAccept E (E.familyOracle D) x
            ((List.ofFn r).take m₁) ((List.ofFn r).drop m₁) = true).card :=
        Nat.mul_le_mul_left _ hcombined
  change 7 * 2 ^ (m₁ + m₂) ≤
      8 * (Finset.univ.filter fun r : BitString (m₁ + m₂) =>
        V.keyedAccept E (E.familyOracle D) x
          ((List.ofFn r).take m₁) ((List.ofFn r).drop m₁) = true).card
  exact hfinal

/-- For fixed enumeration coins, a union bound over the enumerated keys shows that the combined
procedure accepts on at most `1/8` of the verifier coin words on an unsatisfiable instance. -/
private theorem eight_mul_card_keyedAccept_le_of_notMem (V : OraclePCP g)
    (E : KeyEnumeration) (B₁ : Set (List Bool)) {x : Succinct3CNFInstance} (hx : x ∉ Succinct3SAT)
    (hL : 0 < x.labelBits) (e : BitString (E.coins (V.lam.eval (encSuccinct3CNF x).length))) :
    8 * (Finset.univ.filter fun ρ : BitString
      (V.coins (x, E.errExp (V.lam.eval (encSuccinct3CNF x).length))) =>
        V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = true).card ≤
      2 ^ V.coins (x, E.errExp (V.lam.eval (encSuccinct3CNF x).length)) := by
  classical
  let ℓ := V.lam.eval (encSuccinct3CNF x).length
  let s := E.errExp ℓ
  let k := V.coins (x, s)
  let cs := (E.keys (ℓ, List.ofFn e)).toFinset
  let q := 2 ^ k / 2 ^ s
  let A : List Bool → Finset (BitString k) := fun c =>
    Finset.univ.filter fun ρ =>
      V.verifier.run {w | encProd encBits encBits (c, w) ∈ B₁} ((x, s), List.ofFn ρ) = true
  let Ac : Finset (BitString k) := Finset.univ.filter fun ρ =>
    V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = true
  have hkeys : 8 * cs.card ≤ 2 ^ s := by
    have hbound : 8 * E.keyBound.eval ℓ < 2 ^ s := by
      simpa [s] using E.eight_mul_keyBound_lt ℓ
    have hlen : cs.card ≤ E.keyBound.eval ℓ := by
      dsimp [cs]
      exact (List.toFinset_card_le (E.keys (ℓ, List.ofFn e))).trans
        (E.length_keys_le ℓ (List.ofFn e))
    omega
  have hq : ∀ c ∈ cs, (A c).card ≤ q := by
    intro c hc
    have hsnd := V.sound x s {w | encProd encBits encBits (c, w) ∈ B₁} hx
    have hle : (A c).card * 2 ^ s ≤ 2 ^ k := by
      simpa [A, k, s, Nat.mul_comm] using hsnd
    exact (Nat.le_div_iff_mul_le (by positivity)).2 hle
  have hunion : (cs.biUnion A).card ≤ cs.card * q :=
    Finset.card_biUnion_le_card_mul cs A q hq
  have hsub : Ac ⊆ cs.biUnion A := by
    intro ρ hρ
    have hρ' : V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = true :=
      (Finset.mem_filter.mp hρ).2
    have hany : (E.keys (ℓ, List.ofFn e)).any (fun c =>
        V.verifier.run {w | encProd encBits encBits (c, w) ∈ B₁}
          ((x, s), List.ofFn ρ)) = true := by
      simpa [OraclePCP.keyedAccept, ℓ, s, hL] using hρ'
    obtain ⟨c, hc, hrun⟩ := List.any_eq_true.mp hany
    apply Finset.mem_biUnion.mpr
    refine ⟨c, List.mem_toFinset.mpr hc, ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hrun
  have hcard : Ac.card ≤ cs.card * q := (Finset.card_le_card hsub).trans hunion
  calc
    8 * Ac.card ≤ 8 * (cs.card * q) := Nat.mul_le_mul_left 8 hcard
    _ = (8 * cs.card) * q := by ring
    _ ≤ 2 ^ s * q := Nat.mul_le_mul_right q hkeys
    _ ≤ 2 ^ k := by
      dsimp [q]
      simpa [Nat.mul_comm] using Nat.div_mul_le_self (2 ^ k) (2 ^ s)



open Classical in
/-- Node 8.2 (soundness). On an instance that is not satisfiable or has no label bits, the
combined procedure rejects on at least `7/8` of the coin words, whatever the family oracle. -/
theorem OraclePCP.card_keyedAccept_of_notMem (V : OraclePCP g) (E : KeyEnumeration)
    (B₁ : Set (List Bool)) {x : Succinct3CNFInstance}
    (hx : ¬(x ∈ Succinct3SAT ∧ 0 < x.labelBits)) :
    7 * 2 ^ V.keyedCoins E x ≤
      8 * (Finset.univ.filter fun r : BitString (V.keyedCoins E x) =>
        V.keyedAccept E B₁ x
          ((List.ofFn r).take (E.coins (V.lam.eval (encSuccinct3CNF x).length)))
          ((List.ofFn r).drop (E.coins (V.lam.eval (encSuccinct3CNF x).length))) = false).card := by
  classical
  by_cases hL : 0 < x.labelBits
  · have hx' : x ∉ Succinct3SAT := fun h => hx ⟨h, hL⟩
    let ℓ := V.lam.eval (encSuccinct3CNF x).length
    let m := E.coins ℓ
    let s := E.errExp ℓ
    let k := V.coins (x, s)
    let b := 2 ^ k - 2 ^ k / 8
    have hcoeff : 7 * 2 ^ k ≤ 8 * b := by
      dsimp [b]
      have := Nat.div_mul_le_self (2 ^ k) 8
      omega
    have hreject (e : BitString m) :
        b ≤ (@Finset.filter (BitString k)
          (fun ρ => V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = false)
          (fun ρ => Classical.propDecidable
            (V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = false)) Finset.univ).card := by
      let Ac : Finset (BitString k) := Finset.univ.filter fun ρ =>
        V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = true
      let Reject : Finset (BitString k) := Finset.univ.filter fun ρ =>
        V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = false
      let RejectClassical : Finset (BitString k) :=
        @Finset.filter (BitString k)
          (fun ρ => V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = false)
          (fun ρ => Classical.propDecidable
            (V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = false)) Finset.univ
      have hacc : 8 * Ac.card ≤ 2 ^ k := by
        simpa [Ac, ℓ, s, k, m] using
          eight_mul_card_keyedAccept_le_of_notMem V E B₁ hx' hL e
      have hdiv : Ac.card ≤ 2 ^ k / 8 :=
        (Nat.le_div_iff_mul_le (by norm_num)).2 (by simpa [Nat.mul_comm] using hacc)
      have hrejectEq : RejectClassical.card = Reject.card := by
        apply congrArg Finset.card
        ext ρ
        simp [Reject, RejectClassical]
      have hparts : Ac.card + Reject.card = 2 ^ k := by
        have hp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString k)))
          (p := fun ρ => V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = true)
        have hnot : (Finset.univ.filter fun ρ : BitString k =>
            ¬ (V.keyedAccept E B₁ x (List.ofFn e) (List.ofFn ρ) = true)) = Reject := by
          ext ρ
          simp [Reject]
        rw [hnot] at hp
        simpa [Ac] using hp
      have hparts' : Ac.card + RejectClassical.card = 2 ^ k := by
        rw [hrejectEq]
        exact hparts
      change b ≤ RejectClassical.card
      calc
        _ ≤ Reject.card := by
          dsimp [b]
          omega
        _ = RejectClassical.card := hrejectEq.symm
    have htotal : 2 ^ m * b ≤
        (@Finset.filter (BitString (m + k))
          (fun r => V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false)
          (fun r => Classical.propDecidable
            (V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false))
          Finset.univ).card := by
      have hG : 2 ^ m ≤
          (@Finset.filter (BitString m) (fun _ => True)
            (fun _ => Classical.propDecidable True) Finset.univ).card := by
        simp
      exact card_filter_append_ge (m₁ := m) (m₂ := k) (a := 2 ^ m) (b := b)
        (G := fun _ => True)
        (P := fun e ρ => V.keyedAccept E B₁ x e ρ = false)
        hG (fun e _ => hreject e)
    have hfilter :
        (@Finset.filter (BitString (m + k))
          (fun r => V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false)
          (fun r => Classical.propDecidable
            (V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false))
          Finset.univ) =
        (Finset.univ.filter fun r : BitString (m + k) =>
          V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false) := by
      ext r
      simp
    have htotal' : 2 ^ m * b ≤
        (Finset.univ.filter fun r : BitString (m + k) =>
          V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false).card := by
      calc
        _ ≤ (@Finset.filter (BitString (m + k))
          (fun r => V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false)
          (fun r => Classical.propDecidable
            (V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false))
          Finset.univ).card := htotal
        _ = _ := congrArg Finset.card hfilter
    change 7 * 2 ^ (m + k) ≤ 8 *
      (Finset.univ.filter fun r : BitString (m + k) =>
        V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false).card
    calc
      7 * 2 ^ (m + k) = 2 ^ m * (7 * 2 ^ k) := by rw [pow_add]; ring
      _ ≤ 2 ^ m * (8 * b) := Nat.mul_le_mul_left _ hcoeff
      _ = 8 * (2 ^ m * b) := by ring
      _ ≤ 8 * (Finset.univ.filter fun r : BitString (m + k) =>
        V.keyedAccept E B₁ x ((List.ofFn r).take m) ((List.ofFn r).drop m) = false).card :=
          Nat.mul_le_mul_left 8 htotal'
  · have hz : x.labelBits = 0 := by omega
    have hcard : (Finset.univ.filter fun r : BitString (V.keyedCoins E x) =>
        V.keyedAccept E B₁ x
          ((List.ofFn r).take (E.coins (V.lam.eval (encSuccinct3CNF x).length)))
          ((List.ofFn r).drop (E.coins (V.lam.eval (encSuccinct3CNF x).length))) = false).card =
        2 ^ V.keyedCoins E x := by
      simp [OraclePCP.keyedAccept, hz]
    rw [hcard]
    omega

end Cslib.Complexity.MIP

namespace Cslib.Complexity

open Cslib.Kolmogorov

/-- Node 8.2 (TR20-050 Theorem 6.3 in the form used here). If a key enumeration succeeds for the
oracle `D` and the honest proof `g` of a nonadaptive proof system, at every length, then succinct
3-satisfiability (with a positive number of label bits) is decided with bounded error by a
randomized nonadaptive procedure with oracle `D`: enumerate keys, run the verifier on the proof
oracle defined by each key, accept if some key is accepted. -/
theorem KeyEnumeration.positiveLabelSuccinct3SAT_mem_BPPTruthTable {D : Set (List Bool)}
    {g : List Bool → Bool} (E : KeyEnumeration)
    (hE : ∀ ℓ : ℕ, E.Succeeds D fun x : BitString ℓ => g (List.ofFn x)) (V : MIP.OraclePCP g) :
    {x | x ∈ MIP.Succinct3SAT ∧ 0 < x.labelBits} ∈ BPPTruthTable D MIP.encSuccinct3CNF := by
  classical
  obtain ⟨P₁, hP₁⟩ := V.exists_keyedVerifier E
  obtain ⟨P₂, hP₂⟩ := E.exists_familyProc
  obtain ⟨P, hP⟩ := P₁.exists_comp P₂ (g := fun y => y) Turing.MultiTapeTM.ComputableInPolyTime.id'
  refine mem_BPPTruthTable_of_coinCount P (V.computableInPolyTime_keyedCoins E) fun x => ?_
  have hrun : ∀ r : BitString (V.keyedCoins E x), P.run D (x, List.ofFn r) =
      V.keyedAccept E (E.familyOracle D) x
        ((List.ofFn r).take (E.coins (V.lam.eval (MIP.encSuccinct3CNF x).length)))
        ((List.ofFn r).drop (E.coins (V.lam.eval (MIP.encSuccinct3CNF x).length))) := fun r => by
    rw [hP D (E.familyOracle D) (fun y => hP₂ D y) (x, List.ofFn r)]
    exact hP₁ _ x _ (List.length_ofFn (f := r))
  by_cases hx : x ∈ MIP.Succinct3SAT ∧ 0 < x.labelBits
  · have h := V.card_keyedAccept_of_mem E hE hx.1 hx.2
    refine le_trans ?_ (Nat.mul_le_mul_left 3 (Finset.card_le_card
      (s := Finset.univ.filter fun r : BitString (V.keyedCoins E x) =>
        V.keyedAccept E (E.familyOracle D) x
          ((List.ofFn r).take (E.coins (V.lam.eval (MIP.encSuccinct3CNF x).length)))
          ((List.ofFn r).drop (E.coins (V.lam.eval (MIP.encSuccinct3CNF x).length))) = true) ?_))
    · omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hrun r, hr]
      simp [hx]
  · have h := V.card_keyedAccept_of_notMem E (E.familyOracle D) hx
    refine le_trans ?_ (Nat.mul_le_mul_left 3 (Finset.card_le_card
      (s := Finset.univ.filter fun r : BitString (V.keyedCoins E x) =>
        V.keyedAccept E (E.familyOracle D) x
          ((List.ofFn r).take (E.coins (V.lam.eval (MIP.encSuccinct3CNF x).length)))
          ((List.ofFn r).drop (E.coins (V.lam.eval (MIP.encSuccinct3CNF x).length))) = false) ?_))
    · omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hrun r, hr]
      simp [hx]

/-- **A2** (TR20-050 Corollary 6.5). For every optimal prefix-free description method `U`:
`NEXP ⊆ BPP_tt^{R_K}`. -/
theorem NEXP_subset_BPPTruthTable_randomStrings {U : DescriptionMethod (List Bool)}
    (hU : IsOptimalPrefix U) {α : Type} (enc : α ↪ List Bool) :
    NEXP enc ⊆ BPPTruthTable (randomStrings U) enc := by
  intro A hA
  obtain ⟨g, hg, ⟨V⟩⟩ := MIP.exists_oraclePCP
  obtain ⟨E, hE⟩ := hU.exists_keyEnumeration hg
  exact (MIP.polyTimeHard_positiveLabelSuccinct3SAT enc A hA).mem_BPPTruthTable
    (E.positiveLabelSuccinct3SAT_mem_BPPTruthTable hE V)

end Cslib.Complexity
