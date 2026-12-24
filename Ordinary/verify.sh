#!/usr/bin/env bash
# Run from a fresh checkout. A clean rerun can be requested with lake clean first.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
lake --version
lake build
report="$(mktemp)"
trap 'rm -f "$report"' EXIT
lake env lean Audit.lean | tee "$report"
python3 - "$report" <<'PY'
import re, sys
s = open(sys.argv[1], encoding="utf8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for label in ("Bridge.lemma12", "ordinaryColoring", "fewerThan9973"):
    assert "'ColoringRectangles." + label + "' depends on axioms" in s
rows = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", s)
if not rows:
    raise SystemExit("No dependency reports found")
for row in rows:
    unknown = set(x.strip() for x in row.split(",")) - allowed
    if unknown:
        raise SystemExit("Unexpected dependency: " + str(unknown))
print("All reported axiom dependencies are in the allowed set.")
PY
python3 --version
python3 verify_charge.py
bash check_charge.sh
