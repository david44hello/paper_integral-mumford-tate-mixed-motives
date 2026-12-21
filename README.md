# Integral Mumford–Tate Conjecture Proven for Mixed Motives

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v2, 14 pages):** [integral_mumford_tate_mixed_motives_v2.pdf](integral_mumford_tate_mixed_motives_v2.pdf) · [integral_mumford_tate_mixed_motives_v2.tex](integral_mumford_tate_mixed_motives_v2.tex)  
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.25461763 (v2: https://doi.org/10.5281/zenodo.25467243 ; v1: https://doi.org/10.5281/zenodo.25461764)  
**Lean 4 formalization (`v2`):** [`lean/`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/v2/lean)  
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps)

## Summary

For every rational mixed Nori motive over a finitely generated field of characteristic zero, we prove the integral Mumford–Tate conjecture in the sense of uniformly bounded local indices after one finite extension. In every fixed degree, the equations of the residual images modulo sufficiently large primes are precisely the reductions of the integral equations of the Mumford–Tate group. The kernel on the weight-graded object is open in the finite adelic points of the unipotent radical and contains the full integral factors at all sufficiently large primes simultaneously; consequently, adelic openness is equivalent to openness on the graded object. For a finite family of cycles with zero integral Betti class on smooth projective varieties, the joint adelic Abel–Jacobi map over the field cut out by their torsion-free twisted odd cohomologies has open image in the smallest rational Hodge substructure supporting the extension, and for a common target every relation modulo integers prime to one fixed integer comes from complex relations modulo torsion. These results are verified in Lean.

## Lean 4 Verification

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda` 0.4.32 (26 targets on tag `v2`: [`lean/`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/v2/lean)). The formalization proves all main theorems, propositions, and lemmas of the paper (Theorem 1.1 parts (1)–(3), Proposition 1.2, Proposition 2.1, Lemmas 2.2, 2.3, 3.1, 3.2, and 3.3, and both parts of Theorem 4.1) together with the squared-cyclotomic non-openness example and twelve supporting algebraic, arithmetic, and topological theorems; cited external results and geometric realization inputs enter as explicit typed hypothesis structures with no custom Lean axioms.

## Rights

- **Manuscript (`integral_mumford_tate_mixed_motives_v2.pdf` and LaTeX source):** Copyright © Dave Goel 2026. All rights reserved.
- **Lean 4 formalization (`lean/`) and repository metadata/documentation:** Copyright © Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), [`NOTICE`](NOTICE), and [`lean/LICENSE`](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 19:55:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980979** (`2026-12-20 20:49:05 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 00:59:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980999** (`2026-12-21 01:15:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
