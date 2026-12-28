#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ -z "${LEAN_PATH:-}" ]]; then
  cd "$here/.."
  exec lake env bash "$here/check.sh"
fi
test "$(lean --version | cut -d' ' -f3 | tr -d ,)" = '4.37.1'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
for file in Balance Weighted; do
  cp "$here/$file.lean" .
  lean -j1 "$file.lean" 2>&1 | tee report
  python3 -I - "$file" <<'PY'
from pathlib import Path
import re,sys
ns=sys.argv[1]
src=Path(ns+'.lean').read_text()
names=[ns+'.'+n for n in re.findall(r'^theorem ([\w.]+)',src,re.M)]
printed=[n if n.startswith(ns+'.') else ns+'.'+n for n in re.findall(r'^#print axioms ([\w.]+)$',src,re.M)]
if not names or sorted(printed)!=sorted(names):
    sys.exit('Incomplete declaration audit')
log=Path('report').read_text()
for n in names:
    rows=re.findall("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",log)
    if len(rows)!=1 or set(rows[0].replace(' ','').split(','))-{'','propext','Quot.sound','Classical.choice'}:
        sys.exit(f'Check failed for {n}: {rows}')
print(ns, len(names), 'dependency reports checked')
PY
done
