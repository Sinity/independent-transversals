#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run in the pinned Lake environment with Mathlib available.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
if [[ -z "${LEAN_PATH:-}" ]]; then
  cd "$here"
  exec lake env bash "$here/check.sh"
fi
test "$(lean --version | cut -d' ' -f3 | tr -d ,)" = '4.37.1'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$here/Dual.lean" "$tmp/"
cd "$tmp"
lean -j1 Dual.lean 2>&1 | tee report
python3 -I - <<'PY'
from pathlib import Path
import re
source = Path("Dual.lean").read_text()
names = re.findall(r"^#print axioms (\S+)", source, re.M)
expected = ["Agreement." + name for name in re.findall(r"^theorem (\w+)", source, re.M)]
if not names or sorted(names) != sorted(expected):
    raise SystemExit("A theorem is missing from the axiom audit")
out = Path("report").read_text()
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
if sorted(name for name, _ in reports) != sorted(names):
    raise SystemExit("Missing or unexpected axiom report")
for name, body in reports:
    if set(body.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom for {name}")
print(f"Verified the axiom lists of all {len(names)} theorems")
PY
