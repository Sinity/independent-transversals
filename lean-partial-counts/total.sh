#!/usr/bin/env bash
# Run from the repository root with lake env bash lean-partial-counts/total.sh.
set -euo pipefail
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
src="$(cd "$(dirname "$0")" && pwd)"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$src"
export LEAN_PATH="$out:$LEAN_PATH"
mkdir -p "$out"/{Ring,Total,Activity,FreeLabel}
build() {
  local mod
  for mod in "$@"; do
    sha256sum "$mod.lean"
    lean -j1 -o "$out/$mod.olean" "$mod.lean"
  done
}
(
  cd ../lean-two-inequalities
  build FreeLabel/Choices Activity/Expansion Activity/Signs Activity/Abel Activity/Sign Activity/Coeff Activity/Polynomial Activity/Avoid Activity/Scalar Definitions FreeLabel/RingValue FreeLabel/Minimum FreeLabel/Criterion FreeLabel/Split FreeLabel/Variance FreeLabel/Star FreeLabel/Forest FreeLabel/Restrict CheckFree Activity/Main Activity/RingStep Activity/RingAvoid Activity/RingGood Activity/RingThree Activity/Newton Activity/RingUpper Activity/RingUpperThree Activity/RingUpperGood Activity/RingUpperAvoid Activity/RingCompare
)
build ExactRows Ring/Cycle Ring/Fibre Ring/Main Ring/Sharp Ring/Three Ring/Structure Ring/Component Ring/Total Ring/TotalEquality Ring/Four Ring/FourBound Ring/FourRows Ring/FourEquality Ring/Parts Total/Choices Total/Main Total
sha256sum CheckTotal.lean
lean -j1 CheckTotal.lean | tee "$out/reports"
while read -r name; do
  report=$(grep -F "'$name' " "$out/reports")
  [[ $report == "'$name' does not depend on any axioms" ]] && continue
  prefix="'$name' depends on axioms: ["
  [[ $report == "$prefix"*"]" ]] || { echo "Missing report for $name" >&2; exit 1; }
  axioms=${report#"$prefix"}
  axioms=${axioms%]}
  for axiom in ${axioms//,/ }; do
    case "$axiom" in
      propext|Classical.choice|Quot.sound) ;;
      *) echo "Unexpected dependency $axiom in $name" >&2; exit 1 ;;
    esac
  done
done < <(sed -n 's/^#print axioms //p' CheckTotal.lean)
echo 'All reports passed.'
