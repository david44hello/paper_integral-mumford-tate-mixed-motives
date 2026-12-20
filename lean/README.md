# Lean 4 formalization: Integral Mumford–Tate for mixed motives

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives).

This folder contains a Lean 4 formalization of the main deductions of *Integral Mumford–Tate Conjecture Proven for Mixed Motives* (Theorems 1.1 and 4.1, Propositions 1.2 and 2.1, Lemmas 2.2, 2.3, 3.1, 3.2, and 3.3, together with the squared-cyclotomic obstruction and twelve supporting algebraic, arithmetic, and topological theorems), using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and explicit typed hypothesis structures for cited external results and geometric realization inputs outside Mathlib, with separate compatibility and regression witnesses checked in `Supporting.lean`.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the statement-by-statement map, explicit hypotheses, proof routes, and verification modes.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain`) and run from `lean/`. This folder provides two distinct Comparator targets:

1. **Standalone single-target registry comparison (Proposition 2.1 alone, Mathlib-only Challenge, default `comparator.json`):**

   ```bash
   lake build RegistryChallenge RegistrySolution
   lake comparator --config=comparator.json
   ```

   `RegistryChallenge.lean` imports Mathlib only and states `MixedMumfordTate.Registry.proposition_2_1_residual` (both directions at fixed degree `D` for all sufficiently large primes, conditional on explicit `ResidualDegreeInputs`) with one intentional `sorry` placeholder checked by Comparator against `RegistrySolution.lean` (which privately imports `MixedMumfordTate` and has zero `sorry`). Metadata for this single-target comparison lives in `formalization.yaml`.

2. **Full 26-target library check and comparison (Sections 1–4, `comparator_full.json`):**

   ```bash
   ./scripts/check.sh
   lake comparator --config=comparator_full.json
   ```

   `./scripts/check.sh` checks frozen statement checksums, scans solution and probe files for disallowed constructs, builds the library together with `Challenge`, `Solution`, `RegistryChallenge`, and `RegistrySolution`, separately compiles `Supporting.lean`, and verifies all 26 theorem axiom reports against `comparator_full.json`, ending with:

   ```text
   Checked 26 comparison targets against the three permitted axioms.
   ```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
