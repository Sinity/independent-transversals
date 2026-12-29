#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Compiles the seven files from empty objects, warnings are errors. Needs Lean 4.37.1 (elan or on PATH), no Mathlib.
# The files print the axioms of their theorems.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1,'
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
cp lean-toolchain ./*.lean "$t/"; cd "$t"
export LEAN_PATH="$t"
for m in Core Masks Fiber Response Colour Direct Boundary; do lean -DwarningAsError=true -o "$m.olean" "$m.lean"; done
echo 'parity blocks: passed'
