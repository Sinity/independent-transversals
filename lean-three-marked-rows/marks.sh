#!/usr/bin/env bash
# Run from the repository root with lake env bash lean-three-marked-rows/marks.sh.
set -euo pipefail
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
src="$(cd "$(dirname "$0")" && pwd)"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$src"
sha256sum Marks/*.lean Marks/Identity/*.lean Marks.lean CheckMarks.lean
export LEAN_PATH="$out:$LEAN_PATH"
mkdir -p "$out/Marks/Identity"
mkdir -p "$out/Ring"
( cd ../lean-partial-counts
  for mod in ExactRows Ring/Cycle Ring/Fibre Ring/Main Ring/Sharp; do
    sha256sum "$mod.lean"
    lean -j1 -o "$out/$mod.olean" "$mod.lean"
  done
)
for mod in Marks/Defs Marks/Move Marks/Collapse Marks/RingSum Marks/Formula Marks/General Marks/Main \
  Marks/Identity/{Search,Data,Check,Classify,Sound,Value,Hosts0,Hosts1,Hosts2,Hosts3,Hosts4,Theorem} Marks; do
  lean -j1 -o "$out/$mod.olean" "$mod.lean"
done
lean -j1 CheckMarks.lean | tee "$out/reports"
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
done < <(sed -n 's/^#print axioms //p' CheckMarks.lean)
echo 'All reports passed.'
