#!/usr/bin/env bash
# From the repository root with pinned dependencies, run
# lake env bash lean-partial-counts/check-ring-sums.sh
set -euo pipefail
lean --version | grep -F 6be762c4573d467cf3159beda61a8e74cc269a36
root=$(cd "$(dirname "$0")/.." && pwd)
if [[ -e "$root/.lake/packages/mathlib/.git" ]]; then
  test "$(git -C "$root/.lake/packages/mathlib" rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
fi
: "${LEAN_PATH:?Use a prepared Mathlib environment}"
out=$(mktemp -d "${TMPDIR:-/tmp}/ring-sums.XXXXXXXX")
if command -v sha256sum >/dev/null; then digest=(sha256sum); else digest=(shasum -a 256); fi
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
mkdir -p "$out"/{Ring,Total,Activity,FreeLabel,Worst,Weight}
build() {
  local mod
  for mod in "$@"; do
    "${digest[@]}" "$mod.lean"
    lean -j1 -o "$out/$mod.olean" "$mod.lean"
  done
}
cd "$root/lean-two-inequalities"
build FreeLabel/Choices Activity/Expansion Activity/Signs Activity/Abel Activity/Sign Activity/Coeff \
  Activity/Polynomial Activity/Avoid Activity/Scalar Definitions FreeLabel/RingValue FreeLabel/Minimum \
  FreeLabel/Criterion FreeLabel/Split FreeLabel/Variance FreeLabel/Star FreeLabel/Forest \
  FreeLabel/Restrict CheckFree Activity/Main Activity/Gadget Activity/Sharp Activity/Digits \
  Activity/RingStep Activity/RingAvoid Activity/RingGood Activity/RingThree Activity/Newton \
  Activity/RingUpper Activity/RingUpperThree Activity/RingUpperGood Activity/RingUpperAvoid Activity/RingCompare
cd "$root/lean-partial-counts"
build ExactRows Ring/Cycle Ring/Fibre Ring/Main Ring/Sharp Ring/Three Ring/Structure Ring/Component \
  Ring/Total Ring/TotalEquality Total/Choices Total/Main
build Total/Strict Total/Step Total/Spread Total/Trace Total/Path Total/Row \
  Worst/Avoid Worst/Sharp Worst/Jump Worst/Endpoint Worst/Support Worst/Continuity \
  Worst/Theorem Worst Total/EveryRow
build Weight/Loss Weight/Gain Weight/Restore Weight/Cells Weight/Main Weight/Transfer Weight/Empty Weight

build Weight/FreeProduct{Basic,Sum,Dominant,}
build Weight/FreeScalar{Certificates,Box,Signs,Unit,Rows,Primary,Lift,Margins,Floors,Analytic,}
build Weight/SharpGain{Calc,Poly,Rates,Integral,Pairs,Open,Restore,Tail,Split,Occ,}
build Weight/Final{Inputs,Scalar,Mean,Buckets,Schedule,Graph,Sum,Ratio,Transfer,Cells,Pre,,Counts,Corollaries}
build Weight/Pair{Close,Poly,Step,Sum,Cell,Values,Pre,Final} Weight/Endpoint

"${digest[@]}" CheckRingSums.lean
lean -j1 -DwarningAsError=true CheckRingSums.lean | tee "$out/reports"
sed -n 's/^#print axioms //p' CheckRingSums.lean | sort -u > "$out/names"
test "$(wc -l < "$out/names")" -eq 232
while read -r name; do
  if [[ "$name" == Weight.FreeScalar.Box.late1 ]]; then
    echo "'$name' does not depend on any axioms"
  else
    echo "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
  fi
done < "$out/names" | sort > "$out/expected"
grep -E ' depends on axioms:| does not depend on any axioms' "$out/reports" | sort > "$out/actual"
diff -u "$out/expected" "$out/actual"
echo 'All 232 axiom reports passed.'
echo 'Hard conflicts through 6300/1369, including 4.6, in the total, graph and empty-weight bounds.'
echo 'Worst-row infimum for all positive activities. Finite row comparison through the crossing only.'
