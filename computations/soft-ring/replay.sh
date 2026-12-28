#!/usr/bin/env bash
# Replays the programs of soft-ring.tex (about one minute), and optionally the Lean proofs.
# Usage: replay.sh [lean-soft-conflicts of Sinity/independent-transversals with a Lean 4.37.1 Mathlib build]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=$(mktemp -d); ids=()
python3 -B -I "$here/soft_certificate.py" 1 > "$out/one" & ids+=($!)
python3 -B -I "$here/soft_certificate.py" 2 > "$out/two" & ids+=($!)
python3 -B -I "$here/reversal.py" > "$out/rev" & ids+=($!)
python3 -B -I "$here/soft_stress.py" 1 1500 > "$out/stress" & ids+=($!)
for i in "${ids[@]}"; do wait "$i"; done
grep -h '^certified' "$out/one" "$out/two"; cat "$out/rev" "$out/stress"
grep -q '^certified through u = 18/25' "$out/one"; grep -q '^certified for 18/25' "$out/two"; grep -q '114802$' "$out/rev"
echo 'PROGRAMS OK'
[ $# = 0 ] && exit; cd "$1"; grep -Fx 'leanprover/lean4:v4.37.1' lean-toolchain
lake build Check CheckRemarks EmptyRows > "$out/lean"
for f in Check CheckRemarks CheckEmptyRows; do lake env lean $f.lean; done | grep 'depends on axioms' | sed 's/.*depends/depends/' | sort | uniq -c
