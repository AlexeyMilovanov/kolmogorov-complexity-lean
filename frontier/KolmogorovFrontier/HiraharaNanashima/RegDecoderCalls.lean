/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegDecoderSample

/-!
# Cobham calls of the decoder

`CallFrag f args out fb K`: a fragment computing `f` of the argument registers into register
`out`, using the scratch frame `[fb, fb+K)`, with a polynomial step bound. The decoder uses
eighteen such calls; their functions are composed from the hypotheses of
`rm_decoder_demand_machine`.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- A verified Cobham call. -/
structure CallFrag {n : ℕ} (f : (Fin n → Word) → Word) (args : Fin n → ℕ) (out fb K : ℕ) where
  /-- the fragment that performs the call -/
  F : Frag
  /-- the constant factor of the polynomial step bound -/
  A : ℕ
  /-- the exponent of the polynomial step bound -/
  e : ℕ
  spec : Spec F
    (fun _ d => fb + K ≤ d.regs.length ∧ ∀ i, fb ≤ i → i < fb + K → d.regs.getD i [] = [])
    (fun _ d => { d with regs := d.regs.set out (f (fun i => d.regs.getD (args i) [])) })
    (fun _ d =>
      A * (∑ i : Fin n, (d.regs.getD (args i) []).length + (d.regs.getD out []).length + 1) ^ e)

/-- Every Cobham function `f` has a call fragment with some frame size `K`, uniformly in the
argument registers `args`, the output register `out` and the frame base `fb` (the arguments and
the output lying below the frame). -/
theorem exists_callFrag {n : ℕ} {f : (Fin n → Word) → Word} (hf : Complexity.Cobham f) :
    ∃ K, ∀ (args : Fin n → ℕ) (out fb : ℕ), (∀ i, args i < fb) → out < fb →
      Nonempty (CallFrag f args out fb K) := by
  obtain ⟨K, A, e, h⟩ := cobham_call hf
  refine ⟨K, fun args out fb hargs hout => ?_⟩
  obtain ⟨gen, hlen, hgen⟩ := h args out fb hargs hout
  exact ⟨⟨Frag.ofGen gen hlen, A, e, Spec.ofCall hlen hgen⟩⟩

/-- A call with a smaller frame works in a larger one. -/
def CallFrag.weaken {n : ℕ} {f : (Fin n → Word) → Word} {args : Fin n → ℕ} {out fb K K' : ℕ}
    (c : CallFrag f args out fb K) (h : K ≤ K') : CallFrag f args out fb K' :=
  ⟨c.F, c.A, c.e, c.spec.mono (fun _ _ hd => ⟨by omega, fun i h1 h2 => hd.2 i h1 (by omega)⟩)
    (fun _ _ _ => le_rfl)⟩

/-- A call fragment, run on the registers of a decoder run `R` at time `E` with the frame
inside the scratch area, produces the data with output register `f` of the arguments, within
the polynomial step bound `c.A * (…) ^ c.e`. -/
theorem CallFrag.fr {n : ℕ} {f : (Fin n → Word) → Word} {args : Fin n → ℕ} {out fb K : ℕ}
    (c : CallFrag f args out fb K) (s : StreamInputs) (R : DR) (E pc ac cc : ℕ) (o : Word)
    (hfb : 29 ≤ fb) (hK : fb + K ≤ 29 + E) {d' : Data}
    (h : (⟨(R.regs E).set out (f (fun i => (R.regs E).getD (args i) [])), pc, ac, cc, o⟩ : Data)
      = d') :
    FR c.F s ⟨R.regs E, pc, ac, cc, o⟩ d'
      (c.A * (∑ i : Fin n, ((R.regs E).getD (args i) []).length +
        ((R.regs E).getD out []).length + 1) ^ c.e) :=
  c.spec.fr ⟨by simp only [DR.regs_length]; omega,
    fun i h1 _ => DR.getD_high R E i (by omega)⟩ h

/-- Monotonicity of a call cost. -/
theorem callCost_le (A e x y : ℕ) (h : x ≤ y) : A * x ^ e ≤ A * y ^ e :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-! ## The call functions -/

/-- Unary to binary: `binCount (replicate c true) = c.bits`. -/
def binCount (w : Word) : Word := Complexity.caseBit₀ w ((w.tail.length + 1).bits) []

/-- `binCount` turns the unary word `true^c` into the binary representation of `c`. -/
theorem binCount_rep (c : ℕ) : binCount (List.replicate c true) = c.bits := by
  cases c with
  | zero => simp [binCount]
  | succ c => simp [binCount, List.replicate_succ, Complexity.caseBit₀]

/-- The first component of the tail of `decParseFn`. -/
def fParseL (v : Fin 1 → Word) : Word := Complexity.pairFst (decParseFn (v 0)).tail
/-- The second component of the tail of `decParseFn`. -/
def fParseC (v : Fin 1 → Word) : Word := Complexity.pairSnd (decParseFn (v 0)).tail
/-- The flag-prefixed word `true :: decFrontFn v` if `decFrontFn v` is nonempty, else `[false]`. -/
def fTest (v : Fin 3 → Word) : Word :=
  Complexity.caseBit₀ (Complexity.nonemptyFlag (decFrontFn v)) (true :: decFrontFn v) [false]
/-- The doubling `w ++ w` of the argument word. -/
def fDbl (v : Fin 1 → Word) : Word := v 0 ++ v 0
/-- The first extraction of the decoded tuple: the second component of the argument. -/
def fExM (v : Fin 1 → Word) : Word := Complexity.pairSnd (v 0)
/-- The second extraction of the decoded tuple: the second component of the first component. -/
def fExN (v : Fin 1 → Word) : Word := Complexity.pairSnd (Complexity.pairFst (v 0))
/-- The third extraction of the decoded tuple: `pairSnd` after two `pairFst`. -/
def fExA (v : Fin 1 → Word) : Word :=
  Complexity.pairSnd (Complexity.pairFst (Complexity.pairFst (v 0)))
/-- The fourth extraction of the decoded tuple: `pairSnd` after three `pairFst`. -/
def fExS (v : Fin 1 → Word) : Word :=
  Complexity.pairSnd (Complexity.pairFst (Complexity.pairFst (Complexity.pairFst (v 0))))
/-- The fifth extraction of the decoded tuple: `pairSnd` after four `pairFst`. -/
def fExP (v : Fin 1 → Word) : Word :=
  Complexity.pairSnd (Complexity.pairFst (Complexity.pairFst (Complexity.pairFst
    (Complexity.pairFst (v 0)))))
/-- The tail of `decBaseFn`. -/
def fBase (v : Fin 4 → Word) : Word := (decBaseFn v).tail
/-- The tail of `decRulerFn`. -/
def fRuler (v : Fin 3 → Word) : Word := (decRulerFn v).tail
/-- The tail of the argument word. -/
def fTail (v : Fin 1 → Word) : Word := (v 0).tail
/-- `decRoundFn` with its last argument converted from unary to binary by `binCount`. -/
def fRound (v : Fin 5 → Word) : Word := decRoundFn ![v 0, v 1, v 2, v 3, binCount (v 4)]
/-- The first component of the argument word. -/
def fFst (v : Fin 1 → Word) : Word := Complexity.pairFst (v 0)
/-- The first component of the second component of the argument word. -/
def fSndFst (v : Fin 1 → Word) : Word := Complexity.pairFst (Complexity.pairSnd (v 0))
/-- The first component of the second component of the second component of the argument. -/
def fSndSndFst (v : Fin 1 → Word) : Word :=
  Complexity.pairFst (Complexity.pairSnd (Complexity.pairSnd (v 0)))
/-- The third iterated second component of the argument word. -/
def fSndSndSnd (v : Fin 1 → Word) : Word :=
  Complexity.pairSnd (Complexity.pairSnd (Complexity.pairSnd (v 0)))

/-! ## Membership in Cobham's algebra -/

/-- A polynomial-time function of one word is a Cobham function of a one-word tuple. -/
theorem cob_unary {f : Word → Word} (hf : f ∈ Complexity.FP) :
    Complexity.Cobham (fun v : Fin 1 → Word => f (v 0)) :=
  Complexity.FP_subset_CobhamFP hf

/-- `List.tail` is polynomial-time computable. -/
theorem fp_tail : List.tail ∈ Complexity.FP :=
  Complexity.CobhamFP_subset_FP Complexity.Cobham.tail

/-- `pairFst` is polynomial-time computable. -/
theorem fp_fst : Complexity.pairFst ∈ Complexity.FP := Complexity.Cobham.fstBlock_mem_FP
/-- `pairSnd` is polynomial-time computable. -/
theorem fp_snd : Complexity.pairSnd ∈ Complexity.FP := Complexity.Cobham.sndBlock_mem_FP

/-- `fParseL` is a Cobham function if `decParseFn` is polynomial-time computable. -/
theorem cob_fParseL (hp : decParseFn ∈ Complexity.FP) : Complexity.Cobham fParseL :=
  cob_unary (f := Complexity.pairFst ∘ List.tail ∘ decParseFn)
    (Complexity.mem_FP_comp (Complexity.mem_FP_comp hp fp_tail) fp_fst)

/-- `fParseC` is a Cobham function if `decParseFn` is polynomial-time computable. -/
theorem cob_fParseC (hp : decParseFn ∈ Complexity.FP) : Complexity.Cobham fParseC :=
  cob_unary (f := Complexity.pairSnd ∘ List.tail ∘ decParseFn)
    (Complexity.mem_FP_comp (Complexity.mem_FP_comp hp fp_tail) fp_snd)

/-- `fTest` is a Cobham function if `decFrontFn` is polynomial-time computable. -/
theorem cob_fTest (hf : Complexity.Cobham.FPn decFrontFn) : Complexity.Cobham fTest := by
  have h := Complexity.Cobham.FPn_imp_cobham hf
  exact Complexity.Cobham.iteFn (Complexity.Cobham.nonemptyFn h)
    ((Complexity.Cobham.comp (Complexity.Cobham.bit true) (fun _ : Fin 1 => h)).of_eq
      (fun v => rfl)) (Complexity.Cobham.const [false])

/-- `fDbl` is a Cobham function. -/
theorem cob_fDbl : Complexity.Cobham fDbl :=
  Complexity.Cobham.appendFn (.proj 0) (.proj 0)

/-- `fExM` is a Cobham function. -/
theorem cob_fExM : Complexity.Cobham fExM := cob_unary (f := Complexity.pairSnd) fp_snd
/-- `fExN` is a Cobham function. -/
theorem cob_fExN : Complexity.Cobham fExN :=
  cob_unary (f := Complexity.pairSnd ∘ Complexity.pairFst) (Complexity.mem_FP_comp fp_fst fp_snd)
/-- `fExA` is a Cobham function. -/
theorem cob_fExA : Complexity.Cobham fExA :=
  cob_unary (f := Complexity.pairSnd ∘ Complexity.pairFst ∘ Complexity.pairFst)
    (Complexity.mem_FP_comp (Complexity.mem_FP_comp fp_fst fp_fst) fp_snd)
/-- `fExS` is a Cobham function. -/
theorem cob_fExS : Complexity.Cobham fExS :=
  cob_unary (f := Complexity.pairSnd ∘ Complexity.pairFst ∘ Complexity.pairFst ∘
      Complexity.pairFst)
    (Complexity.mem_FP_comp (Complexity.mem_FP_comp (Complexity.mem_FP_comp fp_fst fp_fst)
      fp_fst) fp_snd)
/-- `fExP` is a Cobham function. -/
theorem cob_fExP : Complexity.Cobham fExP :=
  cob_unary (f := Complexity.pairSnd ∘ Complexity.pairFst ∘ Complexity.pairFst ∘
      Complexity.pairFst ∘ Complexity.pairFst)
    (Complexity.mem_FP_comp (Complexity.mem_FP_comp (Complexity.mem_FP_comp
      (Complexity.mem_FP_comp fp_fst fp_fst) fp_fst) fp_fst) fp_snd)

/-- `fBase` is a Cobham function if `decBaseFn` is polynomial-time computable. -/
theorem cob_fBase (hb : Complexity.Cobham.FPn decBaseFn) : Complexity.Cobham fBase :=
  Complexity.Cobham.tailFn (Complexity.Cobham.FPn_imp_cobham hb)

/-- `fRuler` is a Cobham function if `decRulerFn` is. -/
theorem cob_fRuler (hr : Complexity.Cobham decRulerFn) : Complexity.Cobham fRuler :=
  Complexity.Cobham.tailFn hr

/-- `fTail` is a Cobham function. -/
theorem cob_fTail : Complexity.Cobham fTail := Complexity.Cobham.tail

/-- `binCount` (on a one-word tuple) is a Cobham function if `decCountFn` is. -/
theorem cob_binCount (hc : Complexity.Cobham decCountFn) :
    Complexity.Cobham (fun v : Fin 1 → Word => binCount (v 0)) := by
  refine Complexity.Cobham.iteFn (.proj 0) ?_ (Complexity.Cobham.const [])
  exact (Complexity.Cobham.comp hc (fun _ : Fin 1 => Complexity.Cobham.tailFn (.proj 0))).of_eq
    (fun v => rfl)

/-- `fRound` is a Cobham function if `decRoundFn` is polynomial-time computable and
`decCountFn` is Cobham. -/
theorem cob_fRound (hr : Complexity.Cobham.FPn decRoundFn) (hc : Complexity.Cobham decCountFn) :
    Complexity.Cobham fRound := by
  have h := Complexity.Cobham.FPn_imp_cobham hr
  have hb := cob_binCount hc
  refine (Complexity.Cobham.comp h (gs := ![fun v => v 0, fun v => v 1, fun v => v 2, fun v => v 3,
    fun v => binCount (v 4)]) ?_).of_eq ?_
  · intro i
    fin_cases i
    · exact .proj 0
    · exact .proj 1
    · exact .proj 2
    · exact .proj 3
    · exact (Complexity.Cobham.comp hb (fun _ : Fin 1 => Complexity.Cobham.proj 4)).of_eq
        (fun v => rfl)
  · intro v
    simp only [fRound]
    congr 1
    funext i
    fin_cases i <;> rfl

/-- `decStepFn` is a Cobham function if it is polynomial-time computable. -/
theorem cob_fStep (hs : Complexity.Cobham.FPn decStepFn) : Complexity.Cobham decStepFn :=
  Complexity.Cobham.FPn_imp_cobham hs

/-- `fFst` is a Cobham function. -/
theorem cob_fFst : Complexity.Cobham fFst := cob_unary (f := Complexity.pairFst) fp_fst
/-- `fSndFst` is a Cobham function. -/
theorem cob_fSndFst : Complexity.Cobham fSndFst :=
  cob_unary (f := Complexity.pairFst ∘ Complexity.pairSnd) (Complexity.mem_FP_comp fp_snd fp_fst)
/-- `fSndSndFst` is a Cobham function. -/
theorem cob_fSndSndFst : Complexity.Cobham fSndSndFst :=
  cob_unary (f := Complexity.pairFst ∘ Complexity.pairSnd ∘ Complexity.pairSnd)
    (Complexity.mem_FP_comp (Complexity.mem_FP_comp fp_snd fp_snd) fp_fst)
/-- `fSndSndSnd` is a Cobham function. -/
theorem cob_fSndSndSnd : Complexity.Cobham fSndSndSnd :=
  cob_unary (f := Complexity.pairSnd ∘ Complexity.pairSnd ∘ Complexity.pairSnd)
    (Complexity.mem_FP_comp (Complexity.mem_FP_comp fp_snd fp_snd) fp_snd)

end RM
end HiraharaNanashima
