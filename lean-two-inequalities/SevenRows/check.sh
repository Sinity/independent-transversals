#!/usr/bin/env bash
# In lean-two-inequalities run: bash SevenRows/check.sh
# Writes the Lean data from the certificates and builds the theorem for seven rows.
set -euo pipefail
cd "$(dirname "$0")/.."
for w in 1000000 4100000 1110000 0111111 4111110; do
  python3 SevenRows/generate.py "../computations/deletions/certificates/7-$w.json" SevenRows/Data
done
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} lake build SevenRows.Second | tee SevenRows/Data/build.log
grep -F "'seven_rows_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound]" SevenRows/Data/build.log
