#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -IB bernstein.py
python3 -IB audit.py
python3 -IB check.py
python3 -IB stitch.py example.json --law --mask 0 3 5 | python3 -IB -c '
import json,sys
from fractions import Fraction
d=json.load(sys.stdin)
if not (len(d["edge_densities"])==5 and Fraction(d["collision"])<=Fraction(1,2)):
    raise SystemExit("CLI mismatch")
print("CLI mask 0,3,5",d["collision"])'
python3 -IB expand.py triangle.json example.json --exact
