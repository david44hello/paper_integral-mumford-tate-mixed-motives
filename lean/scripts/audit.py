#!/usr/bin/env python3
"""Validate the dependency of each mapped theorem on the three standard Lean axioms."""
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
# Version 1.10 — Compare the ordered claim map, full/registry comparator configs, audit, and probes.
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def targets():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as source:
        names = [row["lean_declaration"] for row in csv.DictReader(source, delimiter="\t")]
    full_cfg = ROOT / "comparator_full.json"
    cfg_path = full_cfg if full_cfg.exists() else ROOT / "comparator.json"
    config = json.loads(cfg_path.read_text())
    if len(names) != 26 or len(set(names)) != len(names) or names != config["theorem_names"]:
        sys.exit("Check the ordered list of 26 distinct targets.")
    if set(config["permitted_axioms"]) != STANDARD:
        sys.exit("Unexpected permitted axioms.")
    reg_cfg = json.loads((ROOT / "comparator.json").read_text())
    if set(reg_cfg["permitted_axioms"]) != STANDARD:
        sys.exit("Unexpected permitted axioms in comparator.json.")
    return names


def reports(names, text):
    results = REPORT.findall(text)
    if [name for name, _ in results] != names:
        sys.exit("Lean reports differ from the ordered probe list.")
    for name, entries in results:
        extra = {entry.strip() for entry in entries.split(",") if entry.strip()} - STANDARD
        if extra:
            sys.exit(f"Unexpected axioms for {name}: {sorted(extra)}")
    return results


def probe_names(probe, names):
    code = (ROOT / probe).read_text()
    expected = re.findall(r"^#print axioms (\S+)$", code, re.M)
    if probe != "PrintAxioms.lean" and expected != names:
        sys.exit(f"{probe} and claim map differ.")
    if not expected or not set(expected) <= set(names):
        sys.exit(f"Unexpected selection in {probe}.")
    return expected


def run_probe(probe, names):
    expected = probe_names(probe, names)
    result = subprocess.run(["lake", "env", "lean", probe], cwd=ROOT,
                            stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="", file=sys.stderr if "--markdown" in sys.argv else sys.stdout)
    result.check_returncode()
    return reports(expected, result.stdout)


def main():
    names = targets()
    run_probe("PrintAxioms.lean", names)
    results = run_probe("Audit.lean", names)
    if sys.argv[1:] == ["--markdown"]:
        print("# Lean axiom reports\n\nA proof may still take explicit hypotheses. See the claim map.\n")
        for name, entries in results:
            print(f"* `{name}` uses {entries or 'no axioms'}.")
        print("\nCopyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.")
    else:
        print(f"Checked {len(names)} comparison targets against the three permitted axioms.")


if __name__ == "__main__":
    main()
