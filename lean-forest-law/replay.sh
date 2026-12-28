#!/usr/bin/env bash
# Clean replay of the ten modules.
#   bash replay.sh PROJECT [SRC]   PROJECT: Lake project with Mathlib 58f6e1ab... built or fetched from cache
#                                  SRC: directory with the ten files (default: lean/ next to this script)
# Every run uses a new empty directory for the project oleans. Only Mathlib oleans are reused.
# Stops at the first module that fails. Exit code 0 only if all ten compile.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); project=$(cd "$1" && pwd); src=$(cd "${2:-$here/lean}" && pwd)
order=(Link Bounds MeanA HiddenA System Forest WeightB Forests Main Target)
rev=$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)
[[ $rev == 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf ]] || { echo "wrong Mathlib $rev"; exit 2; }
[[ -z $(git -C "$project/.lake/packages/mathlib" status --porcelain --untracked-files=no) ]] || { echo "Mathlib modified"; exit 2; }
cd "$project"
lean --version; echo "Mathlib $rev"
[[ $(lean --version) == *"version 4.37.1"* ]] || exit 2
build=$(mktemp -d "${TMPDIR:-/tmp}/forestreplay.XXXXXXXX"); trap 'rm -rf -- "$build"' EXIT
[[ -n ${KEEP:-} ]] && { trap - EXIT; echo "$build" > "$KEEP"; }
path=$(lake env printenv LEAN_PATH)
for m in "${order[@]}"; do
  echo "== $m $(sha256sum < "$src/$m.lean" | cut -d' ' -f1)"
  s=$SECONDS
  ( cd "$src" && LEAN_PATH="$build:$path" lean -j1 -o "$build/$m.olean" "$m.lean" ) 2>&1
  rc=$?; echo "-- $m exit $rc, $((SECONDS-s)) s"
  [[ $rc == 0 ]] || { echo "FAILED $m"; exit 1; }
done
echo "ALL TEN MODULES COMPILED"
