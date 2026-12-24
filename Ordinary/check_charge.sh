#!/usr/bin/env bash
# Run after lake build in the directory containing lakefile.toml.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake env lean Compare.lean | python3 verify_charge.py --lean -
