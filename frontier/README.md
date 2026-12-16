# Kolmogorov complexity on top of cslib-frontier

A separate Lake package inside this repository. The main library `KolmogorovMathlib` (repository
root) depends on Mathlib only and has no machine model with resource bounds. The results of this
package need Turing machines, complexity classes, circuits and probabilistic computation, so they
are stated with the definitions of [cslib-frontier](https://github.com/cslib-community/cslib-frontier)
and proved on top of it. The main library does not depend on this package, and this package does
not depend on the main library.

## Layout

| Directory | Contents |
|---|---|
| `KolmogorovFrontier/RandomStringsOracle/` | The set `R_K` of random strings of prefix-free complexity as an oracle: `BPP ⊆ P_tt^{R_K}`, `BPP^{R_K} = P^{R_K}`, `NEXP ⊆ BPP_tt^{R_K}`, `EXP^NP ⊆ BPP^{R_K}`, hence `EXP^NP ⊆ P^{R_K}`. The final statements are in `Main/`. |
| `KolmogorovFrontier/HiraharaNanashima/` | Theorem 6.1 of Hirahara and Nanashima, with its proof, in a form where the block-size threshold may depend on the source and the accuracy. For a family of sources the following are equivalent: compressibility with respect to the universal time-bounded semimeasure, compressibility of large blocks in the sense of time-bounded Kolmogorov complexity, predictability, and predictability by the rejection algorithm of the paper. The statement is `HNEquivalenceTarget` in `Targets.lean`; `hnEquivalence` in `Skeleton.lean` proves it for a universal machine constructed in the development. The form with the threshold `n ≥ (1/ε)^1.01` for all sources is recorded as `RKCompressiblePublished` and is not proved here. Polynomial-time computability is membership in the class `CobhamFP` of the base library (the algebra of Cobham); the facts about that class used here are in `Cobham/`. |
| `KolmogorovFrontier/Hirahara18/` | Hirahara's worst-case to average-case reduction for time-bounded Kolmogorov complexity (2018): if `DistNP ⊆ AvgP`, then `GapMINKT` with an additive gap of order `√s log n` is in `PromiseRP ∩ PromiseCoRP` and with a multiplicative gap in `PromiseP`; conversely, a deterministic algorithm for the additive gap gives an errorless heuristic for `MINKT` under Hirahara's distribution. Stated with the definitions of the base library. |
| `KolmogorovFrontier/NWDecoder/` | The Nisan–Wigderson generator over a concatenated Reed–Solomon ∘ Hadamard code with a list decoder, a greedy weak design, and the bound on the time-bounded complexity of a string whose generator output a test distinguishes. |
| `KolmogorovFrontier/ProbKolmogorov/` | Probabilistic and randomized time-bounded complexity `pK^t`, `rK^t`: basic properties, success amplification, and optimal coding theorems for samplable distributions. |
| `KolmogorovFrontier/Distinguishing/` | Distinguishing complexity `CD^t`: basic properties, and the bounds of Buhrman, Fortnow and Laplante for members of sets in `P`, of sparse sets and relative to an oracle. |
| `KolmogorovFrontier/KTLayer/` | Random-access complexity `KT`: basic properties, comparison with `K`, `K^t` and Levin's `Kt`, `KT` of truth tables against circuit size, and `MKTP ∈ NP` with its oracle versions. |
| `KolmogorovFrontier/AvgBPP/` | Average-case complexity under the universal distribution: the theorem of Li and Vitányi (expected running time under the universal ensemble equals worst-case time up to a constant factor), Theorem 16 of Bogdanov and Trevisan, and inclusions, amplification and closure under reductions of the randomized average-case classes. |
| `KolmogorovFrontier/LiuPassLinear/` | One-way functions exist if and only if `K^t` is mildly hard on average, for near-linear time bounds `t(n) ≥ (1 + ε) n` (after Liu and Pass). |
| `KolmogorovFrontier/SymmetryOfInfo/` | Polynomial-time symmetry of information refutes one-way functions; under `SAT ∈ P`, time-bounded symmetry of information holds with polynomial time overhead and logarithmic error. |
| `KolmogorovFrontier/InteractiveKC/` | Interactive Kolmogorov complexity of Ball, Liu, Mazor and Pass: monotonicity and invariance, a polynomial-time interpreter of clocked interacting machines, disjointness of the promise problem `RIKtP`, and its hardness from Diffie–Hellman-style key agreement. |
| `KolmogorovFrontier/KeyAgreementHardness/` | Key agreement implies that the interactive Kolmogorov problems `RIKtP` and `CIPair` are not in `IoPromiseBPP`. |
| `KolmogorovFrontier/KeyAgreementAmp/` | Amplification of weak key agreement (disagreement `κ^{-α}`, guessing bound `1 - κ^{-β}`, `β < α`) to key agreement, with Holenstein's uniform hard-core lemma. |
| `KolmogorovFrontier/KeyAgreementConverse/` | Key agreement from the hardness of `RIKtP` on `QDelta`; with the previous chapters, the equivalence of key agreement with that hardness for logarithmic thresholds. |
| `KolmogorovFrontier/Shared/` | Definitions used by several chapters: randomized average-case classes, distinguishing and nondeterministic complexity, probabilistic and random-access complexity, clocked interacting machines, infinitely-often promise classes and protocols. |

## Conventions

The package follows the rules of cslib-frontier (module system, file headers, linter settings,
namespaces `Cslib.*`), so that a file can be proposed there by moving it and renaming the module
prefix `KolmogorovFrontier` in its imports.

## Building

```
cd frontier
lake build
```

The base library is pinned by revision in `lakefile.toml`; `lean-toolchain` must equal the one of
the base library at that revision. Only the modules of the base library that this package imports
are built.

The package uses the Lean version of its base library (`lean-toolchain`), which can differ from the
version of the main library at the repository root. The continuous integration of the repository
builds the main library only.
