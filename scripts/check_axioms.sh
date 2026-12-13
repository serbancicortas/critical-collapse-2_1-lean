#!/usr/bin/env bash
# Print the axioms used by the 20 main theorems. Expected for each: [propext, Classical.choice, Quot.sound].
# Run from the repository root after `lake build`.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean scripts/CheckAxioms.lean
