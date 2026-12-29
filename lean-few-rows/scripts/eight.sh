#!/usr/bin/env bash
# Eight rows. Run `lake exe cache get` in lean-few-rows first, then
#
#     bash scripts/eight.sh
#
# Writes the Lean data from certificates/rows8.gz to FewRows/Eight/Data/Compact and builds
# CheckEight and EightBKO. If it is interrupted, start it again and it goes on where it stopped.
# JOBS (default 4) limits the number of modules built at the same time.
set -euo pipefail
cd "$(dirname "$0")/.."
data=FewRows/Eight/Data/Compact
if [[ ! -f $data/order.txt ]]; then
  t=$(mktemp -d)
  trap 'rm -rf "$t"' EXIT
  python3 -IB scripts/eight.py certificates/rows8.gz ../computations/few-rows/eight/verify.cpp "$t/tables" --staged
  g++ -std=c++20 -O3 -ftrapv scripts/eight_audit.cpp -o "$t/audit"
  (cd "$t/tables" && "$t/audit")
  rm -rf "$data"
  python3 -IB scripts/eight_fast.py "$t/tables" . Compact all --pack
fi
echo "Lean data, SHA-256: $(sed "s|.*|$data/&.lean|" "$data/order.txt" | xargs cat | sha256sum | cut -d' ' -f1)"
echo "expected:           ccf115cc1c20b484c08bd74073871e98afa032b9b8ca97b6a742343f7fb96aec"
LEAN_NUM_THREADS=${JOBS:-4} lake build CheckEight EightBKO
lake env lean scripts/eight_axioms.lean | tee "$data/axioms.log"
test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$data/axioms.log")" = 9
test "$(wc -l < "$data/axioms.log")" = 9
echo "Eight rows: all checks passed."
