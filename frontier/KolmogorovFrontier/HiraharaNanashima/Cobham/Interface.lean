/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham.Defs

/-!
# The class `FP` as Cobham's algebra

In this development the class `FP` of polynomial-time functions on bit strings *is* Cobham's
class `CobhamFP`, and `Cobham.FPn` is the predicate `Cobham` itself.  The statements follow the
library Complexitylib, where `FP` was defined through Turing machines and `FPn` through `FP` and
`Cobham.encodeVec`; here the passages between the two views are the identity.

## Main definitions and results

- `FP` — the polynomial-time functions, defined as `CobhamFP`
- `Cobham.FPn` — polynomial time at a fixed arity, defined as `Cobham`
- `FP_subset_CobhamFP`, `CobhamFP_subset_FP`, `CobhamFP_eq_FP` — the comparison of the two views
- `Cobham.FPn_imp_cobham`, `Cobham.cobham_imp_FPn`, `Cobham.fpn_proj` — the same for `FPn`
-/


@[expose] public section

namespace HiraharaNanashima

namespace Complexity

/-- The class `FP` of polynomial-time functions on bit strings: Cobham's class. -/
abbrev FP : Set (List Bool → List Bool) := CobhamFP

/-- Every function of `FP` is in Cobham's class. -/
theorem FP_subset_CobhamFP : FP ⊆ CobhamFP := fun _ h => h

/-- Every function of Cobham's class is in `FP`. -/
theorem CobhamFP_subset_FP : CobhamFP ⊆ FP := fun _ h => h

/-- Cobham's class is `FP`. -/
theorem CobhamFP_eq_FP : CobhamFP = FP := rfl

namespace Cobham

/-- A fixed-arity function is polynomial-time when it is in Cobham's algebra. -/
abbrev FPn {n : ℕ} (f : (Fin n → List Bool) → List Bool) : Prop := Cobham f

/-- A polynomial-time fixed-arity function is in Cobham's algebra. -/
theorem FPn_imp_cobham {n : ℕ} {f : (Fin n → List Bool) → List Bool} :
    FPn f → Cobham f := id

/-- A function of Cobham's algebra is polynomial-time at its arity. -/
theorem cobham_imp_FPn : ∀ {n : ℕ} {f : (Fin n → List Bool) → List Bool},
    Cobham f → FPn f := id

/-- Projections are polynomial-time at every arity. -/
theorem fpn_proj {n : ℕ} (i : Fin n) : FPn (fun v : Fin n → List Bool => v i) :=
  Cobham.proj i

end Cobham

end Complexity

end HiraharaNanashima
