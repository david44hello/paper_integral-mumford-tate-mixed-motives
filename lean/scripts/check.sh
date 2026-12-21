#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
# Version 1.00 — Check frozen signatures, solution hygiene, and axiom dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|extern|csimp|axiom|debug\.skipKernelTC)\b' \
  MixedMumfordTate.lean MixedMumfordTate Solution.lean PrintAxioms.lean Audit.lean Supporting.lean
then
  echo 'Unexpected construct in solution or probe.' >&2
  exit 1
else
  status=$?
  if ((status != 1)); then exit "$status"; fi
fi
test "$(grep -c '^  sorry$' Challenge.lean)" = 26
test "$(grep -ow 'sorry' Challenge.lean | wc -l)" = 26
lake env lean --version
lake build
lake build Challenge Solution
lake env lean Supporting.lean
python3 scripts/audit.py
