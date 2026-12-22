# Lean 4 formalization: Integral Mumford–Tate for mixed motives

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives).

This directory contains a Lean 4 formalization of 26 statements for *Integral Mumford–Tate Conjecture Proven for Mixed Motives* — 13 supporting algebraic, arithmetic, and topological implications (including a quotient model of the Section 1 squared-cyclotomic example) and 13 abstract conditional versions of Theorems 1.1 and 4.1, Propositions 1.2 and 2.1, and Lemmas 2.2, 2.3, and 3.1–3.3 — using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and explicit theorem-hypothesis structures encoding cited results, standard facts, geometric realization data, and intermediate arguments of this paper (the underlying motives and cycles are not formalized in Lean).

See [lean/WHAT_TO_READ.md](WHAT_TO_READ.md) for the statement-by-statement map, explicit theorem inputs, and verification record.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain`), then run from `lean/`:

```bash
./scripts/check.sh
```

A clean verification finishes with:

```text
Checked 26 comparison targets against the three permitted axioms.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
