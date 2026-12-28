#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Compiles all modules of this folder and of ../lean-forest-law/lean from empty objects and audits the axioms.
#   check.sh PROJECT [PART]      PART = forest, blocks, cactus or all (default)
# PROJECT is a Lake project with Lean 4.37.1 and the Mathlib revision of lean-energy/lake-manifest.json, with a built Mathlib.
# JOBS=n compiles n modules at the same time (default 1, about 25 minutes for all parts on one core).
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd); forest=$here/../lean-forest-law/lean; part=${2:-all}
cd "$1"; LEAN_PATH=$(lake env printenv LEAN_PATH)
lean --version | grep -F 'version 4.37.1,'
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
cp "$forest"/*.lean "$tmp"
[[ $part == forest || $part == cactus ]] || cp "$here"/blocks/*.lean "$tmp"
[[ $part == forest || $part == blocks ]] || cp "$here"/cactus/*.lean "$tmp"
cd "$tmp"
python3 -I - "$part" <<'PY'
import re, sys
from pathlib import Path
mods = {f.stem: f.read_text() for f in Path('.').glob('*.lean')}
for name, text in mods.items():
    if re.search(r'\b(sorry|native_decide|admit)\b|^\s*axiom\b', re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S), re.M):
        raise SystemExit(f'forbidden word in {name}')
wanted = {'forest': 'Thick.forest_law Thick.mass_law Thick.forest_law_mass Thick.forest_law_weighted Thick.card_restrictions Thick.card_transversals Thick.thick_of_process Audit.forest_theorem Audit.stitch_theorem',
          'blocks': 'Thick.processLaw_marginals Thick.processLaw Thick.thickForestLaw',
          'cactus': 'Cactus.cactus_strong Cactus.cactus_good Cactus.attach_cactus Cactus.minimal_structure Cactus.minimal_blocks Cactus.few_rows'}
part = sys.argv[1]
names = [n for p, w in wanted.items() if p in ('forest', part) or part == 'all' for n in w.split()]
tops = ['Audit'] + (['Process'] if part in ('blocks', 'all') else []) + (['CacFinal', 'CacMin', 'CacFew', 'CacBlock'] if part in ('cactus', 'all') else [])
reports = []
for top in tops:   # one report file per top module: forest and cactus modules need not be imported together
    here = [n for n in names if (n.startswith('Cactus') == top.startswith('Cac')) and (top.startswith('Cac') or (n in wanted['blocks'].split()) == (top == 'Process'))]
    if top.startswith('Cac'):
        here = [n for n in here if re.search(r'^(theorem|lemma) ' + n.split('.')[1] + r'\b', mods[top], re.M)]
    mods['Report' + top] = f'import {top}\n' + ''.join(f'#print axioms {n}\n' for n in here)
    Path(f'Report{top}.lean').write_text(mods['Report' + top]); reports += here
assert sorted(reports) == sorted(names), (reports, names)
Path('names').write_text('\n'.join(names))
rules = ['all: ' + ' '.join(m + '.olean' for m in mods)]
for m, text in mods.items():
    deps = [d for d in re.findall(r'^import (\w+)\s*$', text, re.M) if d in mods]
    rules.append(f"{m}.olean: {m}.lean {' '.join(d + '.olean' for d in deps)}\n\t@lean -j1 -o $@ $< > {m}.log 2>&1 || (head -20 {m}.log; exit 1)\n\t@echo compiled {m}")
Path('Makefile').write_text('\n'.join(rules) + '\n')
PY
make -s -j"${JOBS:-1}" all
cat Report*.log
python3 -I - <<'PY'
import re
from pathlib import Path
text = ''.join(f.read_text() for f in Path('.').glob('Report*.log'))
got = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text))
assert set(got) == set(Path('names').read_text().split()), 'missing or unexpected report'
for name, body in got.items():
    assert not set(re.split(r',\s*', body)) - {'propext', 'Classical.choice', 'Quot.sound'}, name
print(f'All modules compiled, standard axioms for all {len(got)} theorems')
PY
