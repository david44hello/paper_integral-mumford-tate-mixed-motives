# Integral Mumford–Tate Conjecture Proven for Mixed Motives

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v5, 19 pages):** [integral_mumford_tate_mixed_motives_v5.pdf](integral_mumford_tate_mixed_motives_v5.pdf) · [integral_mumford_tate_mixed_motives_v5.tex](integral_mumford_tate_mixed_motives_v5.tex)
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.25461763 (v5: https://doi.org/10.5281/zenodo.25585159 ; v4: https://doi.org/10.5281/zenodo.25522377 ; v3: https://doi.org/10.5281/zenodo.25500744 ; v2: https://doi.org/10.5281/zenodo.25467243 ; v1: https://doi.org/10.5281/zenodo.25461764 )
**Hexagon:** https://hexagonmath.org/2612.05194
**MathPreprints master record:** https://mathpreprints.org/IFTQG.FTYSY
**Lean 4 formalization (`.lean` code pinned at immutable tag `v4`, unchanged from `v2`):** [`lean/`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/v4/lean)
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps)

## Summary

Beyond pure cohomology and 1-motives, integral bounds and adelic openness for Galois images of mixed motives remained open. For every rational mixed Nori motive M over a finitely generated field K of characteristic zero, we prove the integral Mumford-Tate conjecture: over one finite extension F/K, the l-adic Galois images Gamma_l have uniformly bounded local indices [G(Z_l) : Gamma_l] in the Mumford-Tate group G. Fix D >= 0. For all sufficiently large l, we show that the degree-<= D residual equations modulo l are reductions of the integral equations of G. We also prove that the adelic kernel Gamma cap U(A_f) is open in U(A_f) and contains the product of U(Z_l) over all primes l outside a finite set S, reducing full adelic openness to the graded quotient R. For finite families of homologically trivial cycles Z_i on smooth projective varieties X_i, over the field L trivializing their pure twisted odd cohomologies, the joint adelic Abel-Jacobi image c(G_L) of G_L = Gal(K-bar/L) is open in its smallest Hodge support W; for a common ambient variety and codimension, complex relations modulo torsion recover all finite-level relations coprime to a fixed modulus.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/v4/lean (checked with lake comparator using nanoda 0.4.32). 13 of 26 checked statements prove supporting algebraic, arithmetic, and topological implications (including a quotient model of the Section 1 squared-cyclotomic example, with three supporting statements taking abstract residual, congruence-lift, and smallest-support structure laws), and 13 prove abstract conditional versions of Theorem 1.1 jointly and parts (1)–(3), Propositions 1.2 and 2.1, Lemmas 2.2, 2.3, and 3.1–3.3, and Theorem 4.1 parts (a) and (b), from cited results, standard facts, geometric realization data, and intermediate arguments of this paper (including the affine two-prime selection, container descent, and packet construction, wire-size comparisons, specialization, graded-image and local exponential arguments, and Abel–Jacobi realization and splitting comparisons) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The underlying motives and cycles are not formalized in Lean.

## Rights

- **Manuscript (`integral_mumford_tate_mixed_motives_v5.pdf`, LaTeX source, and figures):** Copyright © Dave Goel 2026. All rights reserved.
- **Lean 4 formalization (`lean/`) and repository metadata/documentation:** Copyright © Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), [`NOTICE`](NOTICE), and [`lean/LICENSE`](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 19:55:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980979** (`2026-12-20 20:49:05 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 00:59:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980999** (`2026-12-21 01:15:04 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v3/SHA256SUMS.txt) (34 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-22 00:18:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981116** (`2026-12-22 00:29:23 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v4/SHA256SUMS.txt) (35 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 10:28:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/main/timestamps/v5/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-24 01:05:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981373** (`2026-12-24 01:36:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
