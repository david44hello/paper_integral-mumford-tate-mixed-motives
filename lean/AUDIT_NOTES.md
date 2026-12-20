# Audit notes

This document summarizes the mechanical verification checks, axiom boundaries, and source attribution boundaries for the Lean 4 formalization of *Integral Mumford–Tate Conjecture Proven for Mixed Motives*.

## 1. Frozen signature boundary

The six files recorded in `FROZEN_STATEMENTS_SHA256SUMS` (`MixedMumfordTate/Defs/{WeightAlgebra,AdelicTopology,AffineComparison,MixedMotive,AbelJacobi}.lean` and `Challenge.lean`) remain byte-identical to the locked statement revision. All 26 theorem proofs live in `MixedMumfordTate/Proofs/` and are linked into `MixedMumfordTate/Paper/Statements.lean` via private imports (`import MixedMumfordTate.Proofs.*`) so that the elaborated types of `Challenge` and `Solution` match identically.

## 2. Axiom and hygiene boundaries

- All 26 mapped declarations in `CLAIM_MAP.tsv` and `comparator_full.json` depend solely on Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound` (recorded in `AUDIT.md` via `scripts/audit.py --markdown`). Separately, the standalone single-target registry declaration `MixedMumfordTate.Registry.proposition_2_1_residual` in `comparator.json` depends solely on those same three standard axioms (verified directly via `#print axioms` on `RegistrySolution`, outside `AUDIT.md`).
- Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, or `debug.skipKernelTC` appear anywhere in the shipped Lean source files outside `Challenge.lean` and `RegistryChallenge.lean` (specifically `MixedMumfordTate/`, `Solution.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `Audit.lean`, and `Supporting.lean`; `Challenge.lean` holds exactly the 26 intentional library placeholders and `RegistryChallenge.lean` holds exactly the 1 intentional registry placeholder).
- `Supporting.lean` compiles with zero errors, zero warnings, and zero `sorry`.

## 3. Source boundaries for explicit hypothesis structures

- **Section 1 (`Prop12CitedInputs`):** Barez `[B, Thms. A, B, Cor. 5.2]` preserving `[B, §2]` (`[PC]` in Barez's geometric interpretation of the cited archive; no replay of the external archive tree is claimed) + Goel `[D, Thm. A]` after killing the finite component quotient on `M ⊕ ℚ(1)`, Tannakian projection to `M`, the Long–Le Blanc `[LL, Lem. 4.1]` affine presentation, and local lattice stabilization with open local stabilizers.
- **Section 2 (`PureSeedModel`, `OneRowKernelInputs`, `ResidualDegreeInputs`):**
  - `seedTransportedSize` is interpreted relative to the lower-chain subgroup `(T_0 / N_t T_0)^2` at the same embedding and flag state, so no cross-packet equality of absolute kernel sizes is asserted.
  - `pure_seed_selection` is restricted to `IsAdmissibleSeedSubgroup` (monodromy-invariant subgroups between `T_0` and `T_1`), packaging the source-backed general geometric inputs independently of Lemma 2.2: `[MP, Lem. 8.1, Prop. 8.2]`, `[P, pp. 17–18]` (finite-coefficient affine-pencil specialization before rational projection, common saturated markings, CRT), `[MP, Thm. 5.2, Thm. 5.4 p. 32, §9.3a–b pp. 71–72]` (the two conditioned frames on a preserved chain with trivial quotient monodromy), `[P, pp. 18–19]` (enlarged restriction via `[P, Lem. 4.2]` and `[AC, Cor. G.11, Thm. G.12]`), and `[P, Prop. 3.2, pp. 19–23]` / `[MP, Prop. 11.2]`.
  - `hot_upper_bound_dyadic`, `reference_hot_quotient_of_box_separation`, and `cold_row_image_vanishing` separate the general wire-size laws (`[P, §4.1, §4.3, §5.1 pp. 24–26]`, `[MP, §5.1]`) from the Lemma 2.3 row-kernel construction and Lagrange cardinality deduction.
  - Dyadic actions and evaluations use an arbitrary characteristic-zero field `K2` (instantiated at `ℚ_2`), and residual lifting uses local integral rings `R_loc ℓ` (`ℤ_ℓ`) with an injective ring homomorphism `toFrac : R_loc ℓ →+* K_loc ℓ` (`ℚ_ℓ`) and a ring homomorphism `toRes : R_loc ℓ →+* ZMod ℓ` (no surjectivity or rational approximation assumed).
- **Section 3 (`MixedMotiveData`, `GradedImageCitedInputs`, `GajdaPetersenCitedInput`):**
  - `exp_prod_open_of_basis` is documented as a derived closed-subgroup criterion from the ultrametric inverse function theorem (Glöckner, *Endomorphisms of Lie groups over local fields*, Lemma 4.8, p. 21; cf. Mathlib `HasStrictFDerivAt.map_nhds_eq_of_equiv` and `Subgroup.isOpen_of_mem_nhds`).
  - `GradedImageCitedInputs` separates the projective cohomology index bound (`[D, Lem. 7.1]` + `[P, Thm. 1.1(1)]`) from the nonabelian cohomology exact sequence (`H^1(𝔽_p, N)`), twisted Lang's theorem on connected `N⁰` over `𝔽_p`, and Hensel smooth lifting; the graded-image bound is deduced in Lean.
  - `GajdaPetersenCitedInput` applies `[GP, Thm. 1.1]` on the ambient single-scheme cohomology `H^q(Y)(b)` equalized via `kunneth_gp_single_scheme`.
- **Section 4 (`AbelJacobiSetup`, `CommonTargetSetup`):** Conditional on the stated exact-kernel Galois realization, cleared splitting lifts, unipotent section compatibility, profinite reduction compatibility, and rational Griffiths pushout splitting criterion covering both unlettered paragraphs of Theorem 4.1 (distinguished as `(a)` and `(b)` in `CLAIM_MAP.tsv`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
