#!/usr/bin/env bash
# Run from the repository root with lake env bash lean-five-tests/six.sh.
set -euo pipefail
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
src="$(cd "$(dirname "$0")" && pwd)"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$src"
checks=(CheckSix.lean CheckSplit.lean Equality.lean)
sha256sum FourRows/*.lean FourRows.lean Check.lean "${checks[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
mkdir -p "$out/FourRows"
for mod in Arith Link Defs Count Identity Choices Bound Main Panel Decide Scan Remainder Weighted WeightedIdentity Mix Six SixTests Split; do
  lean -j1 -o "$out/FourRows/$mod.olean" "FourRows/$mod.lean"
done
lean -j1 -o "$out/FourRows.olean" FourRows.lean
for file in "${checks[@]}"; do lean -j1 "$file"; done | tee "$out/reports"
while read -r name; do
  report=$(grep -E "^'(FourRows\.)?${name//./\\.}' " "$out/reports")
  [[ $report == *"' does not depend on any axioms" ]] && continue
  prefix="${report%%\[*}["
  [[ $report == *"' depends on axioms: ["*"]" ]] || { echo "Missing report for $name" >&2; exit 1; }
  axioms=${report#"$prefix"}
  axioms=${axioms%]}
  for axiom in ${axioms//,/ }; do
    case "$axiom" in
      propext|Classical.choice|Quot.sound) ;;
      *) echo "Unexpected dependency $axiom in $name" >&2; exit 1 ;;
    esac
  done
done < <(sed -n 's/^#print axioms //p' "${checks[@]}")
echo 'All reports passed.'
