#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Compiles HalfLoad.lean and the modules it imports from empty objects and audits the axioms.
#   check.sh PROJECT REPO
# PROJECT is a Lake project with Lean 4.37.1 and Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf, already built.
# REPO is a checkout of github.com/Sinity/independent-transversals with the folders lean-local-lemma and lean-helper-bounds.
# OBJ=dir keeps the object files there and reuses those that exist. JOBS=n compiles n modules at the same time (default 1).
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd); repo=$(cd -- "$2" && pwd)
cd "$1"; LEAN_PATH=$(lake env printenv LEAN_PATH)
lean --version | grep -F 'version 4.37.1,'
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
obj=${OBJ:-$tmp/obj}; mkdir -p "$obj"; obj=$(cd -- "$obj" && pwd); export LEAN_PATH="$obj:$LEAN_PATH"
python3 -I - "$here" "$repo" "$obj" > "$tmp/Makefile" <<'PY'
import re, sys
from pathlib import Path
here, repo, obj = map(Path, sys.argv[1:])
roots = [here, repo / 'lean-local-lemma', repo / 'lean-helper-bounds', repo]
mods, todo = {}, ['HalfLoad']
while todo:
    m = todo.pop()
    if m in mods: continue
    rel = m.replace('.', '/') + '.lean'
    root = next((r for r in roots if (r / rel).is_file()), None)
    if root is None:
        if m.split('.')[0] in ('Mathlib', 'Lean', 'Init', 'Std', 'Batteries', 'Aesop'): continue
        raise SystemExit(f'module {m} not found')
    text = (root / rel).read_text()
    if re.search(r'\b(sorry|native_decide|admit)\b|^\s*axiom\b', re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S), re.M):
        raise SystemExit(f'forbidden word in {m}')
    deps = re.findall(r'^(?:public )?import (?:all )?([\w.]+)', text, re.M)
    mods[m] = (root, rel, deps); todo += deps
o = lambda m: f"{obj}/{m.replace('.', '/')}.olean"
print('all: ' + o('HalfLoad'))
for m, (root, rel, deps) in mods.items():
    print(f"{o(m)}: {' '.join(o(x) for x in deps if x in mods)}")
    print(f"\t@mkdir -p $(dir $@); cd '{root}' && lean -j1 -DautoImplicit=false -o $@.tmp {rel} > $@.log 2>&1 || {{ cat $@.log; exit 1; }}; mv $@.tmp $@; echo compiled {m}")
PY
rm -f "$obj/HalfLoad.olean"
make -j "${JOBS:-1}" -f "$tmp/Makefile" all
grep 'depends on axioms' "$obj/HalfLoad.olean.log"
python3 -I - "$obj/HalfLoad.olean.log" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
found = re.findall(r"'(HalfLoad\.\w+)' depends on axioms: \[([^\]]*)\]", text)
want = {'local_lemma', 'uniform_choices', 'listColourings', 'listColourings_uniform', 'rainbowMatchings_uniform'}
assert {n.split('.')[1] for n, _ in found} == want and len(found) == len(want), found
for n, a in found: assert {x.strip() for x in a.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}, (n, a)
print(f'HalfLoad compiled, standard axioms for all {len(found)} theorems')
PY
