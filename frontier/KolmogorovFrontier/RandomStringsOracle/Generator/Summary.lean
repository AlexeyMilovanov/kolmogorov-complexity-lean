/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Generator.Hybrid
public import KolmogorovFrontier.RandomStringsOracle.Generator.SelfCorrection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound

/-!
# The generator theorem

The generator is the seed-revealing generator of the block function
`glAmp h t`, where `h` is the code word of the truth table in a code with unique local decoding
and `t` is a large enough arity. Its reconstruction is the chain of four reconstruction
procedures: the hybrid argument, the Goldreich–Levin step, the direct product step and
self-correction; the keys of the chain are enumerated (Hirahara, ECCC TR20-050, Theorem 5.4 and
Lemma 5.5, with this generator in place of the one of Sudan, Trevisan and Vadhan).

## Main definitions

* `Cslib.Complexity.ampStretch`, `Cslib.Complexity.ampArity`, `Cslib.Complexity.ampWidth`,
  `Cslib.Complexity.ampGenerator`: the parameters and the generator built from a code.

## Main results

* `Cslib.Complexity.exists_generator_keyEnumeration`: the generator theorem.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Circuits.Boolean

/-- The number of blocks of the generator, which is its stretch. -/
def ampStretch (c ℓ : ℕ) : ℕ :=
  2 * ℓ.size + c + 1

/-- The arity of the direct product, for the inverse distance `a` of the code. -/
abbrev ampArity (a : ℕ → ℕ) (c ℓ : ℕ) : ℕ :=
  dpArity (a ℓ) (4 * ampStretch c ℓ)

/-- The width of a block, for positions of `n ℓ` bits. -/
abbrev ampWidth (n a : ℕ → ℕ) (c ℓ : ℕ) : ℕ :=
  ampArity a c ℓ * n ℓ + ampArity a c ℓ

/-- The block function of the generator: the amplification of the code word of the truth table
`T`, on a block read as a word. -/
def ampBit (n a : ℕ → ℕ) (code : ℕ × List Bool × List Bool → Bool) (c ℓ : ℕ) (T : List Bool)
    (y : List Bool) : Bool :=
  glAmp (fun u : BitString (n ℓ) => code (ℓ, T, List.ofFn u)) (ampArity a c ℓ)
    fun i : Fin (ampWidth n a c ℓ) => y.getD i false

/-- The generator built from a code: on `(c, ℓ, T, z)`, the seed-revealing generator of the block
function `ampBit n a code c ℓ T` applied to the seed `z`. -/
def ampGenerator (n a : ℕ → ℕ) (code : ℕ × List Bool × List Bool → Bool)
    (p : ℕ × ℕ × List Bool × List Bool) : List Bool :=
  let (c, ℓ, T, z) := p
  blockGenerator (ampWidth n a c ℓ) (ampStretch c ℓ) (ampBit n a code c ℓ T) z

/-- The block function `ampBit` on a word given as a function on `Fin (ampWidth n a c ℓ)` is the
amplification `glAmp` of the code word of the truth table `T`. -/
theorem ampBit_ofFn (n a : ℕ → ℕ) (code : ℕ × List Bool × List Bool → Bool) (c ℓ : ℕ)
    (T : List Bool) (y : BitString (ampWidth n a c ℓ)) :
    ampBit n a code c ℓ T (List.ofFn y) =
      glAmp (fun u : BitString (n ℓ) => code (ℓ, T, List.ofFn u)) (ampArity a c ℓ) y := by
  simp [ampBit]

/-- The seed length `ampStretch c ℓ * ampWidth n a c ℓ` of the generator is computable in
`(c, ℓ)` when the position length `n` and the inverse distance `a` are computable. -/
theorem computable_ampSeedLength {n a : ℕ → ℕ} (hn : Computable n) (ha : Computable a) :
    Computable fun p : ℕ × ℕ => ampStretch p.1 p.2 * ampWidth n a p.1 p.2 := by
  have hN : Computable (fun p : ℕ × ℕ => n p.2) := hn.comp Computable.snd
  have hA : Computable (fun p : ℕ × ℕ => a p.2) := ha.comp Computable.snd
  have hSize : Computable (fun p : ℕ × ℕ => p.2.size) :=
    (Nat.primrec_size.comp Primrec.snd).to_comp
  have hTwiceSize : Computable (fun p : ℕ × ℕ => 2 * p.2.size) :=
    Computable₂.comp Primrec.nat_mul.to_comp (Computable.const 2) hSize
  have hStretch : Computable (fun p : ℕ × ℕ => ampStretch p.1 p.2) := by
    change Computable (fun p : ℕ × ℕ => (2 * p.2.size + p.1) + 1)
    exact Computable₂.comp Primrec.nat_add.to_comp
      (Computable₂.comp Primrec.nat_add.to_comp hTwiceSize Computable.fst)
      (Computable.const 1)
  have hFourStretch : Computable (fun p : ℕ × ℕ => 4 * ampStretch p.1 p.2) :=
    Computable₂.comp Primrec.nat_mul.to_comp (Computable.const 4) hStretch
  have hArity : Computable (fun p : ℕ × ℕ =>
      dpArity (a p.2) (4 * ampStretch p.1 p.2)) :=
    Computable₂.comp primrec_dpArity.to_comp hA hFourStretch
  have hWidth : Computable (fun p : ℕ × ℕ =>
      dpArity (a p.2) (4 * ampStretch p.1 p.2) * n p.2 +
        dpArity (a p.2) (4 * ampStretch p.1 p.2)) := by
    exact Computable₂.comp Primrec.nat_add.to_comp
      (Computable₂.comp Primrec.nat_mul.to_comp hArity hN) hArity
  change Computable (fun p : ℕ × ℕ => ampStretch p.1 p.2 *
    (dpArity (a p.2) (4 * ampStretch p.1 p.2) * n p.2 +
      dpArity (a p.2) (4 * ampStretch p.1 p.2)))
  exact Computable₂.comp Primrec.nat_mul.to_comp hStretch hWidth

/-- The block width and the stretch are computable from the generator parameters. -/
private theorem computable_ampWidth_and_ampStretch {n a : ℕ → ℕ}
    (hn : Computable n) (ha : Computable a) :
    Computable (fun p : ℕ × ℕ × List Bool => ampWidth n a p.1 p.2.1) ∧
      Computable (fun p : ℕ × ℕ × List Bool => ampStretch p.1 p.2.1) := by
  have hsize : Computable (fun p : ℕ × ℕ × List Bool => p.2.1.size) :=
    (Nat.primrec_size.comp (Primrec.fst.comp Primrec.snd)).to_comp
  have hstretch : Computable (fun p : ℕ × ℕ × List Bool => ampStretch p.1 p.2.1) := by
    change Computable (fun p : ℕ × ℕ × List Bool => 2 * p.2.1.size + p.1 + 1)
    exact (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) hsize)
        Computable.fst)
      (Computable.const 1))
  have hℓ : Computable (fun p : ℕ × ℕ × List Bool => p.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have hdp : Primrec₂ dpArity := by
    apply Primrec₂.mk
    change Primrec (fun p : ℕ × ℕ => 2 ^ 14 * p.1 * (p.1.size + p.2.size + 1) ^ 2)
    have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    have hbase : Primrec (fun p : ℕ × ℕ => p.1.size + p.2.size + 1) := by
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Nat.primrec_size.comp Primrec.fst)
          (Nat.primrec_size.comp Primrec.snd)) (Primrec.const 1)
    have hsquare : Primrec (fun p : ℕ × ℕ => (p.1.size + p.2.size + 1) ^ 2) := by
      exact hpow.comp hbase (Primrec.const 2)
    exact Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const (2 ^ 14)) Primrec.fst) hsquare
  have harity : Computable (fun p : ℕ × ℕ × List Bool => ampArity a p.1 p.2.1) := by
    change Computable (fun p : ℕ × ℕ × List Bool => dpArity (a p.2.1) (4 * ampStretch p.1 p.2.1))
    exact hdp.to_comp.comp
      (ha.comp hℓ)
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) hstretch)
  have hn' : Computable (fun p : ℕ × ℕ × List Bool => n p.2.1) := hn.comp hℓ
  have hwidth : Computable (fun p : ℕ × ℕ × List Bool => ampWidth n a p.1 p.2.1) := by
    change Computable
      (fun p : ℕ × ℕ × List Bool => ampArity a p.1 p.2.1 * n p.2.1 + ampArity a p.1 p.2.1)
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp harity hn') harity
  exact ⟨hwidth, hstretch⟩

/-- A variable-length block of a padded input word, of computable width and at an offset measured
in blocks of that width, is computable. -/
private theorem computable_ofFn_getD_block {α : Type} [Primcodable α]
    {b : α → ℕ} (hb : Computable b) :
    Computable (fun p : (α × ℕ) × List Bool =>
      List.ofFn fun i : Fin (b p.1.1) => p.2.getD (p.1.2 * b p.1.1 + i) false) := by
  let β := (α × ℕ) × List Bool
  have hb' : Computable (fun p : β => b p.1.1) :=
    hb.comp ((Primrec.fst.comp Primrec.fst).to_comp)
  have hstep : Computable₂ (fun p : β => fun q : ℕ × List Bool =>
      q.2 ++ [p.2.getD (p.1.2 * b p.1.1 + q.1) false]) := by
    have hbR : Computable (fun r : β × (ℕ × List Bool) => b r.1.1.1) :=
      hb.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp)
    have hoff : Computable (fun r : β × (ℕ × List Bool) => r.1.1.2 * b r.1.1.1) :=
      (Primrec.nat_mul.to_comp).comp
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp) hbR
    have hidx : Computable (fun r : β × (ℕ × List Bool) =>
        r.1.1.2 * b r.1.1.1 + r.2.1) :=
      (Primrec.nat_add.to_comp).comp hoff
        ((Primrec.fst.comp Primrec.snd).to_comp)
    have hget : Computable (fun r : β × (ℕ × List Bool) =>
        r.1.2.getD (r.1.1.2 * b r.1.1.1 + r.2.1) false) :=
      (Primrec.list_getD false).to_comp.comp
        ((Primrec.snd.comp Primrec.fst).to_comp) hidx
    have hone : Computable (fun r : β × (ℕ × List Bool) =>
        [r.1.2.getD (r.1.1.2 * b r.1.1.1 + r.2.1) false]) :=
      Computable.list_cons.comp hget (Computable.const [])
    have hacc : Computable (fun r : β × (ℕ × List Bool) => r.2.2) :=
      (Primrec.snd.comp Primrec.snd).to_comp
    exact (Computable.list_append.comp hacc hone).to₂
  have hrec : Computable (fun p : β =>
      Nat.rec (motive := fun _ => List Bool) []
        (fun i xs => xs ++ [p.2.getD (p.1.2 * b p.1.1 + i) false]) (b p.1.1)) := by
    exact Computable.nat_rec hb' (Computable.const []) hstep
  apply hrec.of_eq
  intro p
  have heq : ∀ m : ℕ,
      Nat.rec (motive := fun _ => List Bool) []
        (fun i xs => xs ++ [p.2.getD (p.1.2 * b p.1.1 + i) false]) m =
        List.ofFn (fun i : Fin m => p.2.getD (p.1.2 * b p.1.1 + i) false) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_succ_last]
      simpa using congrArg
        (fun xs => xs ++ [p.2.getD (p.1.2 * b p.1.1 + m) false]) ih
  exact heq (b p.1.1)

/-- The seed-revealing generator of a block function is computable when the block width, the
stretch and the block function are computable. -/
private theorem computable_blockGenerator_of_computable {α : Type} [Primcodable α]
    {b k : α → ℕ} {bit : α → List Bool → Bool}
    (hb : Computable b) (hk : Computable k) (hbit : Computable₂ bit) :
    Computable (fun p : α × List Bool => blockGenerator (b p.1) (k p.1) (bit p.1) p.2) := by
  have hkb : Computable (fun a : α => k a * b a) :=
    (Primrec.nat_mul.to_comp).comp hk hb
  have hfirstInput : Computable (fun p : α × List Bool => ((p.1, 0), p.2)) :=
    (Computable.fst.pair (Computable.const 0)).pair Computable.snd
  have hfirst₀ := computable_ofFn_getD_block
    (b := fun a => k a * b a) hkb
  have hfirst := hfirst₀.comp hfirstInput
  have hfirst' : Computable (fun p : α × List Bool =>
      List.ofFn fun i : Fin (k p.1 * b p.1) => p.2.getD i false) := by
    apply hfirst.of_eq
    intro p
    simp only [Nat.zero_mul, Nat.zero_add]
  have hblockWord := computable_ofFn_getD_block (b := b) hb
  have hk' : Computable (fun p : α × List Bool => k p.1) := hk.comp Computable.fst
  have hstep : Computable₂ (fun p : α × List Bool => fun q : ℕ × List Bool =>
      q.2 ++ [bit p.1 (List.ofFn fun i : Fin (b p.1) =>
        p.2.getD (q.1 * b p.1 + i) false)]) := by
    have hα : Computable (fun r : (α × List Bool) × (ℕ × List Bool) => r.1.1) :=
      (Primrec.fst.comp (Primrec.fst)).to_comp
    have hj : Computable (fun r : (α × List Bool) × (ℕ × List Bool) => r.2.1) :=
      (Primrec.fst.comp Primrec.snd).to_comp
    have hz : Computable (fun r : (α × List Bool) × (ℕ × List Bool) => r.1.2) :=
      (Primrec.snd.comp Primrec.fst).to_comp
    have hwordInput : Computable (fun r : (α × List Bool) × (ℕ × List Bool) =>
        ((r.1.1, r.2.1), r.1.2)) := hα.pair hj |>.pair hz
    have hword := hblockWord.comp hwordInput
    have hv := hbit.comp hα hword
    have hone := Computable.list_cons.comp hv (Computable.const [])
    have hacc : Computable (fun r : (α × List Bool) × (ℕ × List Bool) => r.2.2) :=
      (Primrec.snd.comp Primrec.snd).to_comp
    exact (Computable.list_append.comp hacc hone).to₂
  have hlast : Computable (fun p : α × List Bool =>
      Nat.rec (motive := fun _ => List Bool) []
        (fun j xs => xs ++ [bit p.1 (List.ofFn fun i : Fin (b p.1) =>
          p.2.getD (j * b p.1 + i) false)]) (k p.1)) := by
    exact Computable.nat_rec hk' (Computable.const []) hstep
  have hlast' : Computable (fun p : α × List Bool =>
      List.ofFn fun j : Fin (k p.1) => bit p.1 (List.ofFn fun i : Fin (b p.1) =>
        p.2.getD (j * b p.1 + i) false)) := by
    apply hlast.of_eq
    intro p
    have heq : ∀ m : ℕ,
        Nat.rec (motive := fun _ => List Bool) []
          (fun j xs => xs ++ [bit p.1 (List.ofFn fun i : Fin (b p.1) =>
            p.2.getD (j * b p.1 + i) false)]) m =
          List.ofFn (fun j : Fin m => bit p.1 (List.ofFn fun i : Fin (b p.1) =>
            p.2.getD (j * b p.1 + i) false)) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.ofFn_succ_last]
        simpa using congrArg (fun xs => xs ++ [bit p.1 (List.ofFn fun i : Fin (b p.1) =>
          p.2.getD (m * b p.1 + i) false)]) ih
    exact heq (k p.1)
  change Computable (fun p : α × List Bool =>
    (List.ofFn fun i : Fin (k p.1 * b p.1) => p.2.getD i false) ++
      List.ofFn (fun j : Fin (k p.1) => bit p.1 (List.ofFn fun i : Fin (b p.1) =>
        p.2.getD (j * b p.1 + i) false)))
  exact Computable.list_append.comp hfirst' hlast'

/-- The Goldreich–Levin arity is computable from the computable code parameters. -/
private theorem computable_ampArity {a : ℕ → ℕ}
    (ha : Computable a) :
    Computable (fun q : ℕ × ℕ × List Bool => ampArity a q.1 q.2.1) := by
  have hSize : Computable (fun q : ℕ × ℕ × List Bool => q.2.1.size) :=
    (Nat.primrec_size.comp (Primrec.fst.comp Primrec.snd)).to_comp
  have hStretch : Computable (fun q : ℕ × ℕ × List Bool => ampStretch q.1 q.2.1) := by
    change Computable (fun q : ℕ × ℕ × List Bool => 2 * q.2.1.size + q.1 + 1)
    exact (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) hSize)
        Computable.fst)
      (Computable.const 1))
  have hℓ : Computable (fun q : ℕ × ℕ × List Bool => q.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have hA : Computable (fun q : ℕ × ℕ × List Bool => a q.2.1) := ha.comp hℓ
  have hFourStretch : Computable (fun q : ℕ × ℕ × List Bool => 4 * ampStretch q.1 q.2.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4) hStretch
  change Computable (fun q : ℕ × ℕ × List Bool => dpArity (a q.2.1)
    (4 * ampStretch q.1 q.2.1))
  exact Computable₂.comp primrec_dpArity.to_comp hA hFourStretch

set_option maxHeartbeats 400000 in
-- The nested tuple input makes the recursive computability proof exceed
-- the default heartbeat budget during elaboration.
/-- One padded block of width `n ℓ` at a variable block offset is computable. -/
private theorem computable_ampBit_block {n : ℕ → ℕ}
    (hn : Computable n) :
    Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ =>
      List.ofFn fun i : Fin (n r.1.1.2.1) =>
        r.1.2.getD (r.2 * n r.1.1.2.1 + i.val) false) := by
  let β := ((ℕ × ℕ × List Bool) × List Bool) × ℕ
  have hn' : Computable (fun r : β => n r.1.1.2.1) :=
    hn.comp ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp)
  have hstep : Computable₂ (fun r : β => fun q : ℕ × List Bool =>
      q.2 ++ [r.1.2.getD (r.2 * n r.1.1.2.1 + q.1) false]) := by
    have hnR : Computable (fun p : β × (ℕ × List Bool) => n p.1.1.1.2.1) :=
      hn.comp ((Primrec.fst.comp (Primrec.snd.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to_comp)
    have hoff : Computable (fun p : β × (ℕ × List Bool) => p.1.2 * n p.1.1.1.2.1) :=
      (Primrec.nat_mul.to_comp).comp ((Primrec.snd.comp Primrec.fst).to_comp) hnR
    have hidx : Computable (fun p : β × (ℕ × List Bool) =>
        p.1.2 * n p.1.1.1.2.1 + p.2.1) :=
      (Primrec.nat_add.to_comp).comp hoff ((Primrec.fst.comp Primrec.snd).to_comp)
    have hget : Computable (fun p : β × (ℕ × List Bool) =>
        p.1.1.2.getD (p.1.2 * n p.1.1.1.2.1 + p.2.1) false) :=
      (Primrec.list_getD false).to_comp.comp
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp) hidx
    have hone : Computable (fun p : β × (ℕ × List Bool) =>
        [p.1.1.2.getD (p.1.2 * n p.1.1.1.2.1 + p.2.1) false]) :=
      Computable.list_cons.comp hget (Computable.const [])
    have hacc : Computable (fun p : β × (ℕ × List Bool) => p.2.2) :=
      (Primrec.snd.comp Primrec.snd).to_comp
    exact (Computable.list_append.comp hacc hone).to₂
  have hrec : Computable (fun r : β =>
      Nat.rec (motive := fun _ => List Bool) []
        (fun i xs => xs ++ [r.1.2.getD (r.2 * n r.1.1.2.1 + i) false])
        (n r.1.1.2.1)) :=
    Computable.nat_rec hn' (Computable.const []) hstep
  apply hrec.of_eq
  intro r
  have heq : ∀ m : ℕ,
      Nat.rec (motive := fun _ => List Bool) []
        (fun i xs => xs ++ [r.1.2.getD (r.2 * n r.1.1.2.1 + i) false]) m =
      List.ofFn (fun i : Fin m => r.1.2.getD (r.2 * n r.1.1.2.1 + i.val) false) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_succ_last]
      simpa using congrArg
        (fun xs => xs ++ [r.1.2.getD (r.2 * n r.1.1.2.1 + m) false]) ih
  exact heq (n r.1.1.2.1)

/-- The value of `code` on the computed block is computable. -/
private theorem computable_ampBit_codeBit {n : ℕ → ℕ}
    {code : ℕ × List Bool × List Bool → Bool}
    (hblock : Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ =>
      List.ofFn fun i : Fin (n r.1.1.2.1) =>
        r.1.2.getD (r.2 * n r.1.1.2.1 + i.val) false))
    (hcode : Computable code) :
    Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ =>
      code (r.1.1.2.1, r.1.1.2.2, List.ofFn fun i : Fin (n r.1.1.2.1) =>
        r.1.2.getD (r.2 * n r.1.1.2.1 + i.val) false)) := by
  have hℓ : Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ => r.1.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hT : Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ => r.1.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  exact hcode.comp (hℓ.pair (hT.pair hblock))

/-- The mask bit at offset `ampArity * n ℓ + j` is computable. -/
private theorem computable_ampBit_maskBit {n a : ℕ → ℕ}
    (hn : Computable n)
    (hArity : Computable (fun q : ℕ × ℕ × List Bool => ampArity a q.1 q.2.1)) :
    Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ =>
      r.1.2.getD (ampArity a r.1.1.1 r.1.1.2.1 * n r.1.1.2.1 + r.2) false) := by
  have hq : Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ => r.1.1) :=
    (Primrec.fst.comp Primrec.fst).to_comp
  have hK : Computable
      (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ =>
        ampArity a r.1.1.1 r.1.1.2.1) := hArity.comp hq
  have hℓ : Computable
      (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ => r.1.1.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hN : Computable
      (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ => n r.1.1.2.1) := hn.comp hℓ
  have hIndex : Computable
      (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ =>
        ampArity a r.1.1.1 r.1.1.2.1 * n r.1.1.2.1 + r.2) := by
    exact (Primrec.nat_add.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp hK hN) Computable.snd
  have hY : Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ => r.1.2) :=
    (Primrec.snd.comp Primrec.fst).to_comp
  exact (Primrec.list_getD false).to_comp.comp hY hIndex

/-- The xor of the code-mask terms, by primitive recursion on the arity, is computable. -/
private theorem computable_ampBit_xorFold {n a : ℕ → ℕ}
    {code : ℕ × List Bool × List Bool → Bool}
    (hArity : Computable (fun q : ℕ × ℕ × List Bool => ampArity a q.1 q.2.1))
    (hterm : Computable (fun r : ((ℕ × ℕ × List Bool) × List Bool) × ℕ =>
      code (r.1.1.2.1, r.1.1.2.2, List.ofFn fun i : Fin (n r.1.1.2.1) =>
        r.1.2.getD (r.2 * n r.1.1.2.1 + i.val) false) &&
      r.1.2.getD (ampArity a r.1.1.1 r.1.1.2.1 * n r.1.1.2.1 + r.2) false)) :
    Computable (fun p : (ℕ × ℕ × List Bool) × List Bool =>
      Nat.rec (motive := fun _ => Bool) false
        (fun j acc => acc ^^ (code (p.1.2.1, p.1.2.2,
          List.ofFn fun i : Fin (n p.1.2.1) =>
            p.2.getD (j * n p.1.2.1 + i.val) false) &&
          p.2.getD (ampArity a p.1.1 p.1.2.1 * n p.1.2.1 + j) false))
        (ampArity a p.1.1 p.1.2.1)) := by
  have hArityP : Computable
      (fun p : (ℕ × ℕ × List Bool) × List Bool => ampArity a p.1.1 p.1.2.1) :=
    hArity.comp Computable.fst
  have hStepInput : Computable
      (fun r : ((ℕ × ℕ × List Bool) × List Bool) × (ℕ × Bool) => (r.1, r.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have hAcc : Computable
      (fun r : ((ℕ × ℕ × List Bool) × List Bool) × (ℕ × Bool) => r.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hValue := hterm.comp hStepInput
  have hXor := (Primrec.dom_bool₂ Bool.xor).to_comp.comp hAcc hValue
  have hStep : Computable₂ (fun p : (ℕ × ℕ × List Bool) × List Bool =>
      fun q : ℕ × Bool => q.2 ^^ (code (p.1.2.1, p.1.2.2,
        List.ofFn fun i : Fin (n p.1.2.1) =>
          p.2.getD (q.1 * n p.1.2.1 + i.val) false) &&
        p.2.getD (ampArity a p.1.1 p.1.2.1 * n p.1.2.1 + q.1) false)) := hXor.to₂
  exact Computable.nat_rec hArityP (Computable.const false) hStep

/-- The Bool sum over `Fin k` is the natural-number xor fold. -/
private theorem sum_fin_eq_nat_rec_xor (g : ℕ → Bool) :
    ∀ k : ℕ, (∑ j : Fin k, g j.val) = Nat.rec false (fun i acc => acc ^^ g i) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp [Bool.add_eq_xor]

/-- The terms of `glAmp`'s Bool dot product are the blocks and the mask positions of the padded
list. -/
private theorem glAmp_eq_sum_getD_and {m k : ℕ}
    (f : BitString m → Bool) (y : List Bool) :
    glAmp f k (fun i : Fin (k * m + k) => y.getD i false) =
      ∑ j : Fin k,
        (f (fun i : Fin m => y.getD (j.val * m + i.val) false) &&
          y.getD (k * m + j.val) false) := by
  unfold glAmp
  change (∑ j : Fin k,
      f (BitString.block (fun a : Fin (k * m) => y.getD (Fin.castAdd k a) false) j) *
        y.getD (Fin.natAdd (k * m) j) false) = _
  apply Finset.sum_congr rfl
  intro j hj
  have hblock : BitString.block
      (fun a : Fin (k * m) => y.getD (Fin.castAdd k a) false) j =
        (fun i : Fin m => y.getD (j.val * m + i.val) false) := by
    funext i
    simp only [BitString.block_apply, Fin.val_castAdd, finProdFinEquiv_apply_val]
    congr 1
    ring
  rw [hblock]
  simp only [Fin.val_natAdd, Bool.mul_eq_and]

/-- `ampBit` is the xor fold over the arity of the code-mask terms. -/
private theorem ampBit_eq_nat_rec_xor {n a : ℕ → ℕ}
    {code : ℕ × List Bool × List Bool → Bool}
    (p : (ℕ × ℕ × List Bool) × List Bool) :
    ampBit n a code p.1.1 p.1.2.1 p.1.2.2 p.2 =
      Nat.rec false (fun j acc => acc ^^
        (code (p.1.2.1, p.1.2.2,
          List.ofFn fun i : Fin (n p.1.2.1) =>
            p.2.getD (j * n p.1.2.1 + i.val) false) &&
          p.2.getD (ampArity a p.1.1 p.1.2.1 * n p.1.2.1 + j) false))
        (ampArity a p.1.1 p.1.2.1) := by
  unfold ampBit
  rw [glAmp_eq_sum_getD_and]
  exact sum_fin_eq_nat_rec_xor (fun j =>
    code (p.1.2.1, p.1.2.2, List.ofFn fun i : Fin (n p.1.2.1) =>
      p.2.getD (j * n p.1.2.1 + i.val) false) &&
      p.2.getD (ampArity a p.1.1 p.1.2.1 * n p.1.2.1 + j) false)
    (ampArity a p.1.1 p.1.2.1)

/-- The finite Goldreich–Levin amplification `ampBit` is computable uniformly in the computable
parameters and code. -/
private theorem computable_ampBit {n a : ℕ → ℕ}
    {code : ℕ × List Bool × List Bool → Bool}
    (hn : Computable n) (ha : Computable a) (hcode : Computable code) :
    Computable (fun p : (ℕ × ℕ × List Bool) × List Bool =>
      ampBit n a code p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hArity := computable_ampArity ha
  have hblock := computable_ampBit_block hn
  have hcodeBit := computable_ampBit_codeBit hblock hcode
  have hmaskBit := computable_ampBit_maskBit hn hArity
  have hterm := (Primrec.dom_bool₂ Bool.and).to_comp.comp hcodeBit hmaskBit
  have hfold := computable_ampBit_xorFold hArity hterm
  exact hfold.of_eq fun p => (ampBit_eq_nat_rec_xor p).symm

/-- The generator `ampGenerator n a code` is computable when `n`, `a` and `code` are. -/
theorem computable_ampGenerator {n a : ℕ → ℕ} {code : ℕ × List Bool × List Bool → Bool}
    (hn : Computable n) (ha : Computable a) (hcode : Computable code) :
    Computable (ampGenerator n a code) := by
  obtain ⟨hb, hk⟩ := computable_ampWidth_and_ampStretch hn ha
  have hbit := computable_ampBit hn ha hcode
  have hparams : Computable (fun p : ℕ × ℕ × List Bool × List Bool =>
      (p.1, (p.2.1, p.2.2.1))) := by
    exact Computable.fst.pair
      ((Computable.fst.comp Computable.snd).pair
        (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  have hseed : Computable (fun p : ℕ × ℕ × List Bool × List Bool => p.2.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to_comp
  have hreassoc := hparams.pair hseed
  have hblock := computable_blockGenerator_of_computable hb hk hbit.to₂
  exact (hblock.comp hreassoc).of_eq fun p => by simp [ampGenerator]

/-- The stretch `ampStretch c` is computable in polynomial time on unary inputs. -/
theorem computableInPolyTime_ampStretch (c : ℕ) :
    ComputableInPolyTime (ampStretch c) encUnary encUnary := by
  change ComputableInPolyTime (fun ℓ : ℕ => 2 * ℓ.size + c + 1) encUnary encUnary
  have hsize : ComputableInPolyTime (fun ℓ : ℕ => ℓ.size) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.id' (encIn := encUnary)))
  exact ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hsize).unary_add'
    (ComputableInPolyTime.const c)).unary_add' (ComputableInPolyTime.const 1)

/-- Four times the stretch is computable in polynomial time on unary inputs. -/
theorem computableInPolyTime_four_mul_ampStretch (c : ℕ) :
    ComputableInPolyTime (fun ℓ => 4 * ampStretch c ℓ) encUnary encUnary := by
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
    (computableInPolyTime_ampStretch c)

/-- The block width `ampWidth n a c` is computable in polynomial time on unary inputs when `n`
and `a` are. -/
theorem computableInPolyTime_ampWidth {n a : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ha : ComputableInPolyTime a encUnary encUnary) (c : ℕ) :
    ComputableInPolyTime (ampWidth n a c) encUnary encUnary := by
  have hArity : ComputableInPolyTime (ampArity a c) encUnary encUnary :=
    computableInPolyTime_dpArity ha (computableInPolyTime_four_mul_ampStretch c)
  exact (hArity.unary_mul' hn).unary_add' hArity

/-- The number of advice words of the hybrid argument is polynomial: `2 ^ (2 size ℓ + c + 1)` is
at most `2 ^ (c + 3) (ℓ + 1)²`, since `2 ^ size ℓ ≤ 2 (ℓ + 1)`. -/
private lemma exists_two_pow_ampStretch_le_size_bound (ℓ : ℕ) :
    2 ^ ℓ.size ≤ 2 * (ℓ + 1) := by
  by_cases hℓ : ℓ = 0
  · simp [hℓ]
  have hsize : 0 < ℓ.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hℓ)
  have hpow : 2 ^ (ℓ.size - 1) ≤ ℓ := Nat.lt_size.mp (by omega)
  calc
    2 ^ ℓ.size = 2 ^ ((ℓ.size - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (ℓ.size - 1) := by rw [pow_add, pow_one, Nat.mul_comm]
    _ ≤ 2 * ℓ := Nat.mul_le_mul_left 2 hpow
    _ ≤ 2 * (ℓ + 1) := Nat.mul_le_mul_left 2 (by omega)

/-- The number `2 ^ ampStretch c ℓ` of advice words is bounded by a polynomial in `ℓ`. -/
theorem exists_two_pow_ampStretch_le (c : ℕ) :
    ∃ p : Polynomial ℕ, ∀ ℓ, 2 ^ ampStretch c ℓ ≤ p.eval ℓ := by
  refine ⟨Polynomial.C (2 ^ (c + 3)) * (Polynomial.X + 1) ^ 2, ?_⟩
  intro ℓ
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  calc
    2 ^ ampStretch c ℓ = 2 ^ (c + 1) * (2 ^ ℓ.size) ^ 2 := by
      have hexp : ampStretch c ℓ = (c + 1) + ℓ.size * 2 := by
        simp [ampStretch]
        omega
      rw [hexp, pow_add, pow_mul]
    _ ≤ 2 ^ (c + 1) * (2 * (ℓ + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (exists_two_pow_ampStretch_le_size_bound ℓ) 2)
    _ = 2 ^ (c + 3) * (ℓ + 1) ^ 2 := by
      rw [show c + 3 = (c + 1) + 2 by omega, pow_add]
      norm_num
      ring

/-- Chapter 4 for a fixed code: the reconstruction of the generator built from a code with unique
local decoding. -/
theorem exists_reconstruction_ampGenerator {n a : ℕ → ℕ}
    {code : ℕ × List Bool × List Bool → Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ha : ComputableInPolyTime a encUnary encUnary) (hapos : ∀ ℓ, 0 < a ℓ)
    {R₀ : Reconstruction}
    (hR₀ : ∀ (D : Set (List Bool)) (ℓ : ℕ) (f : BooleanFunction ℓ),
      ComputesUpTo D (fun u : BitString (n ℓ) => code (ℓ, truthTable f, List.ofFn u)) (a ℓ) →
      R₀.Achieves D ℓ fun B => ComputesFunction B f)
    (c : ℕ) :
    ∃ R : Reconstruction, ∀ (D : Set (List Bool)) (ℓ : ℕ) (f : BooleanFunction ℓ),
      Distinguishes D (ampStretch c ℓ * ampWidth n a c ℓ) (ampStretch c ℓ)
        (fun z => ampGenerator n a code (c, ℓ, truthTable f, z)) →
      R.Achieves D ℓ fun B => ComputesFunction B f := by
  classical
  have hk := computableInPolyTime_ampStretch c
  have hkpos : ∀ ℓ, 0 < ampStretch c ℓ := fun ℓ => Nat.succ_pos _
  obtain ⟨p, hp⟩ := exists_two_pow_ampStretch_le c
  obtain ⟨R₃, hR₃⟩ := exists_hybrid_reconstruction (computableInPolyTime_ampWidth hn ha c) hk
    hkpos hp
  have hg := computableInPolyTime_four_mul_ampStretch c
  obtain ⟨R₂, hR₂⟩ := exists_glAmp_reconstruction hn ha hg hapos
    (fun ℓ => Nat.mul_pos (by norm_num) (hkpos ℓ))
  have hR₂' : ∀ (D : Set (List Bool)) (ℓ : ℕ) (h : BooleanFunction (n ℓ)),
      (1 / 2 + 1 / ((4 * ampStretch c ℓ : ℕ) : ℝ)) * 2 ^ ampWidth n a c ℓ ≤
        ((Finset.univ.filter fun y : BitString (ampWidth n a c ℓ) =>
          decide (List.ofFn y ∈ D) = glAmp h (ampArity a c ℓ) y).card : ℝ) →
      R₂.Achieves D ℓ fun B => ComputesUpTo B h (a ℓ) := hR₂
  obtain ⟨R₁₂, hR₁₂⟩ := Reconstruction.exists_comp R₀ R₂
  obtain ⟨R, hR⟩ := Reconstruction.exists_comp R₁₂ R₃
  refine ⟨R, fun D ℓ f hD => ?_⟩
  have h₃ : R₃.Achieves D ℓ fun B =>
      (1 / 2 + 1 / (4 * (ampStretch c ℓ : ℝ))) * 2 ^ ampWidth n a c ℓ ≤
        ((Finset.univ.filter fun y : BitString (ampWidth n a c ℓ) =>
          decide (List.ofFn y ∈ B) =
            ampBit n a code c ℓ (truthTable f) (List.ofFn y)).card : ℝ) :=
    hR₃ D ℓ (ampBit n a code c ℓ (truthTable f)) hD
  refine hR D ℓ _ _ h₃ fun B hB => ?_
  have h₂ : R₂.Achieves B ℓ fun B' =>
      ComputesUpTo B' (fun u : BitString (n ℓ) => code (ℓ, truthTable f, List.ofFn u)) (a ℓ) := by
    refine hR₂' B ℓ _ ?_
    simp only [ampBit_ofFn] at hB
    have hcast : ((4 * ampStretch c ℓ : ℕ) : ℝ) = 4 * (ampStretch c ℓ : ℝ) := by push_cast; ring
    rw [hcast]
    exact hB
  exact hR₁₂ B ℓ _ _ h₂ fun B' hB' => hR₀ B' ℓ f hB'

/-- **Chapter 4 (generator theorem; TR20-050 Theorem 5.4 and Lemma 5.5 in the form used here).**
There are a computable seed length `sl (c₁, ℓ)` and a computable generator
`Γ (c₁, ℓ, T, z)` — parameter `c₁`, input length `ℓ`, truth table `T` of a Boolean function on
`ℓ` bits, seed `z` — that stretches seeds of length `sl (c₁, ℓ)` by `2 size ℓ + c₁ + 1` bits,
such that for every `c₁` one key enumeration succeeds for every oracle `D`, every `ℓ` and every
function `f` on `ℓ` bits whose generator `D` distinguishes. -/
theorem exists_generator_keyEnumeration :
    ∃ (sl : ℕ × ℕ → ℕ) (Γ : ℕ × ℕ × List Bool × List Bool → List Bool),
      Computable sl ∧ Computable Γ ∧
      (∀ (c₁ ℓ : ℕ) (T z : List Bool), z.length = sl (c₁, ℓ) →
        (Γ (c₁, ℓ, T, z)).length = sl (c₁, ℓ) + (2 * ℓ.size + c₁ + 1)) ∧
      ∀ c₁ : ℕ, ∃ E : KeyEnumeration,
        ∀ (D : Set (List Bool)) (ℓ : ℕ) (f : BooleanFunction ℓ),
          Distinguishes D (sl (c₁, ℓ)) (2 * ℓ.size + c₁ + 1)
            (fun z => Γ (c₁, ℓ, truthTable f, z)) →
          E.Succeeds D f := by
  obtain ⟨n, a, code, hn, ha, hnc, hac, hcode, hapos, R₀, hR₀⟩ := exists_selfCorrecting_code
  refine ⟨fun p => ampStretch p.1 p.2 * ampWidth n a p.1 p.2, ampGenerator n a code,
    computable_ampSeedLength hnc hac, computable_ampGenerator hnc hac hcode,
    fun c₁ ℓ T z _ => by simp [ampGenerator, ampStretch], fun c₁ => ?_⟩
  obtain ⟨R, hR⟩ := exists_reconstruction_ampGenerator hn ha hapos hR₀ c₁
  obtain ⟨E, hE⟩ := R.exists_keyEnumeration
  exact ⟨E, fun D ℓ f hD => hE D ℓ f (hR D ℓ f hD)⟩

end Cslib.Complexity
