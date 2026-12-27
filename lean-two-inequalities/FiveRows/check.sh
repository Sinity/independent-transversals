#!/usr/bin/env bash
# From the parent Lake project, run lake build Check then lake env bash FiveRows/check.sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
for f in Base Four Budget Average Five Rigidity Equality Examples; do
  echo "Checking $f"
  lean -j1 -o "$out/$f.olean" "$f.lean"
done
