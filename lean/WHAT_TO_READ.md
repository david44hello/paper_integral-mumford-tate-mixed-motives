# What to read: Lean 4 formalization of *Integral Mumford–Tate Conjecture Proven for Mixed Motives*

This guide maps each result of the paper to its Lean 4 declaration, states the exact scope of the proved deductions and the explicit cited hypothesis structures, and explains how to verify every theorem independently.

## 1. Quick verification

From `lean/`:

```bash
./scripts/check.sh
```

This checks:
1. Frozen SHA-256 digests of all five definition files (`MixedMumfordTate/Defs/*.lean`) and the placeholder statement file (`Challenge.lean`).
2. Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, or `debug.skipKernelTC` across `MixedMumfordTate/`, `Solution.lean`, `PrintAxioms.lean`, `Audit.lean`, and `Supporting.lean`.
3. Clean compilation of `MixedMumfordTate`, `Challenge`, `Solution`, and `Supporting.lean` under pinned Lean `v4.35.0` (`lean-toolchain`).
4. Exact match of all 26 mapped theorems in `CLAIM_MAP.tsv` and `comparator_full.json` against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## 2. Architecture and statement map

- **`MixedMumfordTate/Defs/`** (five frozen definition files):
  - `WeightAlgebra.lean`: graded weight actions, strictly weight-lowering matrices, `adMinusOne`, cleared truncated logarithm matrices, commutator test polynomials, dual-number tangent evaluation, degree-`≤ D` polynomials `PolyDegLe`, integral and residual equation ideals `integralEqSubmodule` and `residualEqSubmodule`, nilpotent lower-central-series exponential structures (`NilpotentExpModPrime`), and congruence filtrations (`UnipotentCongruenceFiltration`).
  - `AdelicTopology.lean`: finite adeles via `RestrictedProduct`, positive bounded subgroup index (`HasPositiveBoundedIndex`), integral tails (`ContainsIntegralTail`), and the squared-cyclotomic adelic quotient model (`CyclotomicAdeles`, `cyclotomicSquareAdelic`).
  - `AffineComparison.lean`: smooth affine cohomology setups (`AffineCohomologySetup`), two-prime parameter sequences (`TwoPrimeSequence`), concrete doubled wire embeddings (`embedDoubledModEll`, `embedDoubledModTwoPow`, `embedDoubledModTwoPowTranslated`), pure-seed pullbacks (`liftSubgroupToSeed`), cusp monodromy admissibility (`monodromyMod`, `IsAdmissibleSeedSubgroup`), pure-seed variation models (`PureSeedModel`), one-row kernel setups (`OneRowKernelInputs`), and residual degree setups (`ResidualDegreeInputs`).
  - `MixedMotive.lean`: finite extension towers (`FieldExtensionTower`), Proposition 1.2 cited inputs (`Prop12CitedInputs`), mixed motive data (`MixedMotiveData`), graded image inputs (`GradedImageCitedInputs`), ambient Gajda–Petersen independence (`GajdaPetersenCitedInput`), and bundled Theorem 1.1 inputs (`Theorem11CitedInputs`, `Theorem11AtField`).
  - `AbelJacobi.lean`: two-weight extensions (`TwoWeightExtension`), Abel–Jacobi setups (`AbelJacobiSetup`), and common-target cycle setups (`CommonTargetSetup`).
- **`MixedMumfordTate/Paper/Statements.lean`** and **`Challenge.lean`**: all 26 theorem statements (`13 PROVED GIVEN` rows and `13 PROVED` rows; the 14 printed paper labels comprise split/joint formulations of the nine numbered results together with the squared-cyclotomic example, plus 12 structural, arithmetic, and topological rows). `Statements.lean` imports the seven proof modules privately (`import MixedMumfordTate.Proofs.*`) so its public signatures match `Challenge.lean` identically.
- **`MixedMumfordTate/Proofs/`**: seven modular proof files (`Section1.lean`, `LatticeSmithProofs.lean`, `Section2.lean`, `WeightAlgebraProofs.lean`, `AdelicTopologyProofs.lean`, `Section3.lean`, `Section4.lean`).
- **`Supporting.lean`**: non-vacuity and regression tests (compiled with zero `sorry` and zero warnings).

See `CLAIM_MAP.tsv` for the full 26-row table mapping each paper label to its Lean declaration and status (`PROVED` vs `PROVED GIVEN` explicit external inputs).

## 3. Exact scope of cited external inputs and normalization notes

Across the 26 mapped rows in `CLAIM_MAP.tsv`, the 13 `PROVED GIVEN` rows (`Theorem 1.1` jointly and parts `(1)`–`(3)`, `Proposition 1.2`, `Lemma 2.2`, `Lemma 2.3`, `Proposition 2.1`, `Lemma 3.1`, `Lemma 3.2`, `Lemma 3.3`, and both paragraphs of `Theorem 4.1`, labeled `(a)` and `(b)` in `CLAIM_MAP.tsv`) are proved as **conditional statements** taking explicit structure fields encoding the cited external theorems and geometric realization data of the paper (distinct from directly formalizing or checking those underlying geometric realizations in Lean). The other 13 rows marked `PROVED` (the squared-cyclotomic example plus the 12 algebraic, arithmetic, and topological theorems) are proved directly from their stated mathematical and structural premises (including `TwoWeightExtension.reductive_splitting`) with no cited-theorem or geometric-realization hypothesis structures. No custom Lean axioms are introduced.

### Section 1 (`Proposition 1.2` and squared-cyclotomic caveat)
- `proposition_1_2_rational`: proved from `Prop12CitedInputs` (Barez `[B, Thms. A, B, Cor. 5.2]` preserving Barez's `[B, §2]`/`[PC]` geometric interpretation of the cited all-prime archive + Goel `[D, Thm. A]` Zariski density on `M ⊕ ℚ(1)` after killing the single finite component quotient, Tannakian projection to `M`, the Long–Le Blanc `[LL, Lem. 4.1]` affine presentation, and local lattice stabilization outside finitely many bad primes with open local stabilizers; no replay of the external archive tree is claimed).
- `section_1_squared_cyclotomic_not_open`: `PROVED`, establishing exact **quotient-model local indices** `4` at `p = 2` and `2` at odd `p` in `CyclotomicAdeles`, empty interior and non-openness for every subgroup of `∏_p (ℤ_p^×)^2`, and open-map transfer to `𝔸_f^×` (no equality of the actual cyclotomic image with that product and no unconditional full adelic openness).

### Section 2 (`Lemma 2.2`, `Lemma 2.3`, `Proposition 2.1`)
- **Lower-chain normalization of `seedTransportedSize` (same-marking convention):** In `PureSeedModel`, `seedTransportedSize seq emb st S` denotes the limiting normalized size (along a fixed nonprincipal ultrafilter) of an admissible chain subgroup `S` **relative to the lower-chain reading `(T_0 / N_t T_0)^2` at that same embedding `emb` and flag state `st`**. Every admissible subgroup `S` (`IsAdmissibleSeedSubgroup`) lies between `T_0` and `T_1` and is invariant under `monodromyMod`; subtracting `lift ⊥` at the same `(emb, st)` adjusts only by the bounded cokernel index `c_seed` (zero normalized cost) and cancels from `transportedSize` and all three general wire-size laws without requiring any cross-packet equality of absolute kernel sizes.
- **Common arithmetic markings and conditioned cusp frames:** `PureSeedModel.pure_seed_selection` packages the general source-backed geometric inputs on the fixed affine seed independently of our paper's Lemma 2.2: `[MP, Lem. 8.1, Prop. 8.2]` (smooth affine presentation and dyadic chain), `[P, pp. 17–18]` (*Realization over one fixed field*, finite constant coefficient pullback/products/specialization before rational projection, common saturated markings, and CRT), `[MP, Thm. 5.2, Thm. 5.4 p. 32, §9.3a–b pp. 71–72]` (the Hodge-orthonormal and rescaled Deligne conditioned frames for a preserved chain with trivial quotient monodromy), `[P, pp. 18–19]` (carrying those frames through the enlarged restriction via `[P, Lem. 4.2]` and `[AC, Cor. G.11, Thm. G.12]` on the pure variation), and `[P, Prop. 3.2, pp. 19–23]` with `[MP, Prop. 11.2]` (finite-list concentration estimates on admissible monodromy-invariant chain subgroups). From these inputs, `lemma_2_2_affine_transport` **proves** admissibility of all three lifted tests (`lift S_0`, `lift S_1`, `lift ⊥`) from `monodromy_preserves_T1`, `monodromy_trivial_quot`, and `q_seed_ker_iff`, proves the moving-frame contractions, proves `log N_t / log k_t → B_- + B_+ + 1/ν` and `(b_t log 2 + log ℓ_t) / log k_t → B_+ + 1/ν`, proves the height and concentration-decay bounds (`β_- = 7/8`), and deduces exact equality of both mixed transported sizes.
- **General wire-size laws and container descent (`Lemma 2.3`):** `OneRowKernelInputs` supplies the characteristic-zero dyadic field `K2` (instantiated at `ℚ_2`), `K2`-linear action `rho2`, integral mod-`2^k` reduction `rho2Mod`, finite-extension persistence `dyadic_span_persists`, minimal-dimension container descent (`minimal_container_descent`, giving `W_Z` containing `Δ mod ℓ`, direct-summand unimodular basis `(col, proj)`, `W`-coordinate row-norm lower bound `> ℓ^c`, and low-valuation translate `m ≤ t_val = o(log ℓ)`), and doubled wire construction (`build_wire_sequence`, specifying both `packet1` reference preservation and `packet2` translated transport). `lemma_2_3_affine_kernel` **derives** the contradiction by constructing the explicit row-kernel submodule `K_row` (`S₁ ≤ K_row ≤ S₁ ⊔ J`), proving `|K_row / S₁| ≤ 2^{2 e s - 2(s - t_val)}` via Lagrange's theorem and the valuation lower bound, and combining the three general wire-size laws (`hot_upper_bound_dyadic`, `reference_hot_quotient_of_box_separation`, `cold_row_image_vanishing` with `RowTargetCold` on the full `2^s` group).
- **Local integral lifts and `K2`-density (`Proposition 2.1`):** `kunneth_residual_equalization` and `lattice_inter_mod_prime` are `PROVED`. `proposition_2_1_residual` proves both directions of `I_ℓ = I_D(G) mod ℓ` from `ResidualDegreeInputs`: the converse uses a local integral ring `R_loc ℓ` (instantiated at `ℤ_ℓ`) with injective `toFrac : R_loc ℓ →+* K_loc ℓ` (`ℚ_ℓ`), residue map `toRes : R_loc ℓ →+* ZMod ℓ`, and base-change vanishing on `G_loc_pts ℓ` (no rational approximation assumed); the forward direction uses `K2`-valued dyadic row evaluation and Zariski density of the `K2`-valued dyadic orbit.

### Section 3 (`Lemma 3.1`, `Lemma 3.2`, `Lemma 3.3`, `Theorem 1.1`)
- **Direct algebraic/topological rows (`PROVED`):** `coset_factorial_power_mem`, `weight_ad_minus_one_bijective`, `commutator_log_totalDegree_le` (including degree bound `≤ 2(n - 1)`, matrix-pair evaluation, and dual-number derivative `((n-1)!) * α(adMinusOne z zInv X)`), `nilpotent_lcs_surjective`, `unipotent_congruence_lift`, `subgroup_index_product_bound`, `kunneth_gp_single_scheme`, and `topological_group_relative_and_full_openness`.
- **Cited inputs:**
  - `GradedImageCitedInputs` (`Lemma 3.1`): the projective cohomology index bound (`[D, Lem. 7.1]` and `[P, Thm. 1.1(1)]` uniform bound `C_P`), separated from the nonabelian Galois cohomology exact sequence `H^1(𝔽_p, N)` classifying `f_bar(P(𝔽_p))`-cosets, twisted Lang's theorem on connected `N⁰` over `𝔽_p` (`|H^1(𝔽_p, N)| ≤ compOrder`), and Hensel smooth fiber lifting (`smooth_lift`); the graded-image index bound is deduced in Lean.
  - `MixedMotiveData.exp_prod_open_of_basis` (`Lemma 3.3`): derived closed-subgroup openness criterion for `U(ℚ_p)` from the local ultrametric inverse function theorem (Glöckner, *Endomorphisms of Lie groups over local fields*, Lemma 4.8, p. 21; cf. Mathlib `HasStrictFDerivAt.map_nhds_eq_of_equiv` and `Subgroup.isOpen_of_mem_nhds`) applied to the continuous exponential product map on `ℤ_p^m` along a linear basis of `u_{ℚ_p}`.
  - `GajdaPetersenCitedInput` (`Theorem 1.1(3)`): `[GP, Thm. 1.1]` on the ambient single-scheme cohomology `H^q(Y)(b)` equalized via `kunneth_gp_single_scheme`, with subquotient descent proved in Lean.

### Section 4 (both paragraphs of `Theorem 4.1`, labeled `(a)` and `(b)` in `CLAIM_MAP.tsv`)
- **Direct rows (`PROVED`):** `two_weight_smallest_support` (lift independence, group homomorphism, `G`-equivariance, support property, and minimality) and `pid_kernel_mod_coprime` (Smith normal form kernel reduction modulo every `n ≥ 1` coprime to `b_P`, prime or composite).
- **Conditional realization inputs (`AbelJacobiSetup`, `CommonTargetSetup`):** exact `G_L = ker ρ_T` Galois action with surjective `galToMotive`, cleared splitting lifts, compatibility of the unipotent `W(𝔸_f)` section with `τ`, profinite lattice reduction surjectivity/containment, and the separation of integral Griffiths torsion `torsionRelationSet` from rational pushout splitting (`griffiths_rat_split_iff`, clearing denominators in Lean).

## 4. Non-vacuity and regression witness scope (`Supporting.lean`)

`Supporting.lean` verifies formal compatibility and regression properties across all input structures (0 `sorry`, 0 warnings); the separate witnesses test nonzero structures individually, while the joint rank-0 witness tests consistency in a special case only (they do not construct the full geometric theory):
- `pureSeedModelWitness`: genuine `Filter.hyperfilter ℕ` ultrafilter normalized log-cardinality on `hotPartSubmodule`, proving eventual invariance, `hot_upper_bound_dyadic`, `reference_hot_quotient_of_box_separation`, and `cold_row_image_vanishing` without `False.elim`.
- `oneRowKernelWitness`: `K2 = ℚ_[2]`, uncountable `Gal2 = (ℤ_[2])ˣ` acting by the inverse 2-adic cyclotomic character on coordinate `0`, proper nonzero `P_perp` (`⊥ < P_perp < ⊤`).
- `rank2_swap_translated_wire_test`: standalone algebraic test (`n = 2`, `Δ = ⊥`, `W = ⟨e₀⟩`, swap `e₀ ↔ e₁`, `row = (0, 1)`) verifying `J.map swap = J_trans`, `J_trans ≠ J`, trivial row kernel on `J_trans`, `2^s`-torsion image, and coordinate-`0` separation.
- `shear_raw_subgroup_not_admissible`: standalone test on `ℤ^2` with unipotent shear confirming `pure_seed_selection` excludes non-invariant raw seed subgroups.
- `prop12Witness` on `twoStepTower` (`Supporting.lean`, lines `1460–1491`): separate witness inhabiting `Prop12CitedInputs twoStepTower` independently of `AffPadic`, reused in `jointRank0Motive` (`Supporting.lean`, line `2050`).
- `AffPadic p` (`Supporting.lean`, beginning at line `1496`) and `padicUnipotentCong` (line `1724`): nontrivial 2×2 upper-triangular `p`-adic local topological group `[[a⁻¹, b], [0, 1]]` inhabiting the local `ℚ_p`/`ℤ_p` topological group structure and its `UnipotentCongruenceFiltration` (separate from `prop12Witness`).
- `twoWeightWitness`: nontrivial rank-2 extension with proper nonzero smallest support `⊥ < W < ⊤`.
- `jointRank0Motive` / `jointTheorem11CitedWitness`: rank-0 joint consistency check instantiating `MixedMotiveData`, `ResidualDegreeInputs` (with `R_loc ℓ = ℤ_[ℓ]`, `K_loc ℓ = ℚ_[ℓ]`, `K2 = ℚ_[2]`), `GradedImageCitedInputs`, `GajdaPetersenCitedInput`, and `Theorem11CitedInputs`.

## 5. Independent verification modes and commands

All checks below target the pinned toolchain Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `v4.35.0`, `module` mode. Their scopes are distinct:
- **Standalone single-target registry comparison (`comparator.json`, `formalization.yaml`):** `RegistryChallenge.lean` imports Mathlib only (zero project imports) and states `MixedMumfordTate.Registry.proposition_2_1_residual` (Proposition 2.1 alone, both directions at fixed degree `D` for all sufficiently large primes given explicit `ResidualDegreeInputs`, with one intentional `sorry`); `RegistrySolution.lean` privately imports `MixedMumfordTate` and proves the same declaration with zero `sorry`. Check via `lake comparator --config=comparator.json` (and `--paranoid` or standalone `nanoda 0.4.32`). Theorem 1.1, Theorem 4.1, and unconditional motivic realizations are outside this single-target comparison.
- **Full 26-target library checks (`comparator_full.json`):** `./scripts/check.sh` runs the frozen-hash check, banned-word scan, `#print axioms` audit on the 26 mapped targets, builds `Challenge`, `Solution`, `RegistryChallenge`, and `RegistrySolution`, and separately compiles `Supporting.lean`; `lake comparator --config=comparator_full.json` compares strictly the 26 mapped target declarations (`Challenge` vs `Solution`); and native module replay together with the whole-library export cover the 15 library and solution modules (`MixedMumfordTate.Defs.*`, `MixedMumfordTate.Proofs.*`, `MixedMumfordTate.Paper.Statements`, `MixedMumfordTate`, `Solution`):

- **Packaged build, hygiene, `Supporting.lean` compilation, and axiom audit (from `lean/`):**
  ```bash
  ./scripts/check.sh
  ```
- **Sandboxed `lake comparator` — standalone Proposition 2.1 target (`1` target, `comparator.json`) or full library (`26` targets, `comparator_full.json`), standard mode (`2` checker runs: bundled `nanoda` and Lean default kernel):**
  ```bash
  lake comparator --config=comparator.json
  lake comparator --config=comparator_full.json
  ```
- **Sandboxed `lake comparator` — paranoid mode (`7` checker runs across `6` distinct implementations: bundled `nanoda` twice, `leanchecker-paranoid`, `lean4lean`, `con-leche --verified`, `con-ron --verified`, and Lean default kernel):**
  ```bash
  lake comparator --config=comparator.json --paranoid
  lake comparator --config=comparator_full.json --paranoid
  ```
- **Sandboxed `lake comparator` — standalone `nanoda 0.4.32` (1 registry target or 26 full-library targets):**
  Run `lake comparator --config=comparator_nanoda0432.json` using a copy of `comparator.json` (for the single standalone Proposition 2.1 registry target) or `comparator_full.json` (for the 26 full-library targets) with `enable_nanoda` omitted (or `false`) and `"external_kernels": {"nanoda": ["/path/to/nanoda_bin"]}` pointing to standalone `nanoda 0.4.32` (binary SHA-256 `9b5b5be43b3f7d205ffaf4205a7cf1d537ab7cfd3c8414bf4114638bb0a5cb31`), paired with the Lean default kernel.
- **Native compiled-module replay (15 library and solution modules; distinct from comparator export checks):**
  Both `leanchecker` (binary SHA-256 `12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6`) and `leanchecker-paranoid` (binary SHA-256 `ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274`) independently replayed all 15 library and solution modules (`MixedMumfordTate.Defs.*`, `MixedMumfordTate.Proofs.*`, `MixedMumfordTate.Paper.Statements`, `MixedMumfordTate`, `Solution`). Both native replay and the pinned `leanexport` executable exclude `unsafe`/`partial` compiler helpers; safe proofs cannot depend on them.
- **Whole-library declaration export (15 library and solution modules):**
  All `1,092` distinct safe declarations across the 15 library and solution modules (`27,948`-record export produced by pinned `leanexport`) were accepted by all six bundled export checker runs and checked by standalone `nanoda 0.4.32` with zero typechecking errors (the standalone whole-export pretty-printer reported one axiom-display diagnostic; the exact three-axiom set was independently confirmed by Lean `#print axioms` and the declaration inventory).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
