#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run with the Mathlib dependencies of lean-energy.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
if [[ -z "${LEAN_PATH:-}" ]]; then
  cd "$here/.."
  exec lake env bash "$here/check.sh"
fi
lean --version | grep -F 'version 4.37.1,'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
mkdir DenseLinks
cp "$here/../../DenseLinks/Stationary.lean" DenseLinks/
cp "$here/Split.lean" .
export LEAN_PATH="$tmp:$LEAN_PATH"
lean -j1 -o DenseLinks/Stationary.olean DenseLinks/Stationary.lean
lean -j1 -o Split.olean Split.lean
cat > Audit.lean <<'LEAN'
import Split
#print axioms DenseLinks.exists_stationary
#print axioms ProjectionSplit.fill
#print axioms ProjectionSplit.half
#print axioms ProjectionSplit.stationary
#print axioms ProjectionSplit.score
#print axioms ProjectionSplit.split_pair
LEAN
lean -j1 Audit.lean 2>&1 | tee report
python3 -I - <<'PY'
import re
from pathlib import Path
decls = set(re.findall(r"^theorem (\w+)", Path("Split.lean").read_text(), re.M))
wanted = {"ProjectionSplit." + name for name in decls} | {"DenseLinks.exists_stationary"}
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path("report").read_text())
if {n for n, _ in reports} != wanted or "ProjectionSplit.split_pair" not in wanted:
    raise SystemExit("Missing or unexpected axiom report")
for name, body in reports:
    if set(body.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom for {name}")
print(f"Verified the axiom lists of all {len(reports)} theorems")
PY
