#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run in the pinned Lake environment with Mathlib available.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$here"/{ForestSampling,Blockers}.lean "$tmp/"
if [[ -z "${LEAN_PATH:-}" ]]; then
  cd "$here"
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
fi
test "$(lean --version | cut -d' ' -f3 | tr -d ,)" = '4.37.1'
cd "$tmp"
for file in Blockers ForestSampling; do
  lean -j1 "$file.lean" 2>&1 | tee "$file.log"
  python3 -I - "$file" <<'PY'
from pathlib import Path
import re,sys
dest=Path(sys.argv[1])
expected=re.findall(r"^#print axioms (\S+)",dest.with_suffix(".lean").read_text(),re.M)
output=dest.with_suffix(".log").read_text()
got=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output)
if not expected or [n for n,_ in got]!=expected:
    raise SystemExit('Missing or unexpected axiom report')
for name,body in got:
    if set(body.split(', '))-{'propext','Quot.sound','Classical.choice'}:
        raise SystemExit(f'Unexpected axioms for {name}: {body}')
PY
done
