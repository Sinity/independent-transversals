#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp Cycle.lean "$tmp/"
lake env bash -ec '
  lean --version | grep -F "version 4.37.1,"
  cd "$1"
  exec lean -j1 Cycle.lean
' check "$tmp" 2>&1 | tee "$tmp/report"
python3 -I audit.py "$tmp/report"
