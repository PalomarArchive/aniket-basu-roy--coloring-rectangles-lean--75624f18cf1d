#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
lake --version
lake build
lake env lean Smoke.lean
echo "Executable driver checks passed."
report="$(mktemp)"
trap 'rm -f "$report"' EXIT
lake env lean Audit.lean | tee "$report"
python3 - "$report" <<'PY'
from pathlib import Path
import re, sys
text = Path(sys.argv[1]).read_text(encoding="utf8")
allowed = {"propext", "Classical.choice", "Quot.sound"}
wanted = set(re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M))
if not wanted or not {"ColoringRectanglesPaper.fractional", "ColoringRectanglesPaper.ordinary",
        "RectRound.duration_bound", "RectRound.theorem1_graph",
        "RectRound.LP.verified_reduction", "RectRound.theorem1_lp",
        "RectRound.theorem3_exists", "RectRound.corollary4_exists",
        "RectRound.decrease", "RectRound.theorem3",
        "RectRound.corollary4", "RectRound.corollary5", "RectRound.corollary5_exists"} <= wanted:
    raise SystemExit("Key declarations are missing from Audit.lean")
seen = set()
for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text):
    unknown = {a.strip() for a in body.split(",") if a.strip()} - allowed
    if unknown:
        raise SystemExit(f"Unexpected dependency for {name}: {unknown}")
    seen.add(name)
seen.update(re.findall(r"'([^']+)' does not depend on any axioms", text))
if wanted - seen:
    raise SystemExit(f"Missing axiom report for {wanted - seen}")
print(f"Checked {len(wanted)} declarations against the standard axiom list.")
PY
