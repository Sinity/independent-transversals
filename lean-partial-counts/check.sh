#!/usr/bin/env bash
# Run with lake env bash /path/to/check.sh in a prepared Lake project.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)/ExactRows.lean"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src" "$out/ExactRows.lean"
cd "$out"
sha256sum ExactRows.lean
lean -j1 -o ExactRows.olean ExactRows.lean
names=(ExactRows.System.{mark,step,greedy,ratio,sparse,two,pair_loss,three_deficit,three_average,three,boundary})
echo 'import ExactRows' > Audit.lean
printf '#check %s\n' "${names[@]}" >> Audit.lean
printf '#print axioms %s\n' "${names[@]}" >> Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log ||
    { echo "Missing or unexpected axiom report for $name" >&2; exit 1; }
done
echo "Verified ${#names[@]} theorem reports."
