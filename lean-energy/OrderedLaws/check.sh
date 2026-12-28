#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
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
cp "$here/SharpSix.lean" .
lean -j1 -o SharpSix.olean SharpSix.lean
export LEAN_PATH="$tmp:$LEAN_PATH"
cat > Audit.lean <<'LEAN'
import SharpSix
#print axioms SharpSix.shapes
#print axioms SharpSix.obstruction
#print axioms SharpSix.feasible
LEAN
lean -j1 Audit.lean 2>&1 | tee report
python3 -I - <<'PY'
import re
from pathlib import Path
wanted = set("SharpSix.shapes SharpSix.obstruction SharpSix.feasible".split())
reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", Path("report").read_text())
if {n for n, _ in reports} != wanted or len(reports) != len(wanted):
    raise SystemExit("Missing or unexpected axiom report")
for name, body in reports:
    if body and set(re.split(r",\s*", body.strip())) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom for {name}")
print(f"Verified the axiom lists of all {len(reports)} theorems")
PY
