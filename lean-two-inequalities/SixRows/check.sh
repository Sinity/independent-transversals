#!/usr/bin/env bash
# In lean-two-inequalities run
# lake build Check FreeLabel.Restrict FreeLabel.Split TwoInequalities.EqualitySystems
# lake env bash SixRows/check.sh
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"

compile() {
  echo "Checking $2"
  (cd "$1" && lean -j1 -o "$out/$2.olean" "$2.lean") | tee "$out/$2.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$out/$2.log"; then exit 2; fi
}

compile . Dual
compile . Corners
compile . Six
compile . Bound
compile . Counts
compile . Excess
compile . Finish
compile . Arithmetic
compile ../FiveRows Base
compile ../FiveRows Budget
compile . Slack
compile . Wedge
compile . Single
compile ../FiveRows Four
compile . Engine
compile . Bridge
compile . PairMom
compile . WedgeMom
compile . StarMom
compile . PathMom
compile . Induced
compile . GroupMu
compile . Light
compile . Price
compile . SystemPrice
compile . ChargeJoin
compile . Redistribute
compile . SixRows
compile . Tight
compile ../FiveRows Average
compile ../FiveRows Five
compile ../FiveRows Rigidity
compile ../FiveRows Equality
compile . PairReduction
compile . Rigid
compile . SixEquality
compile . Statement
for name in reciprocal equality counts links; do
  grep -F "'six_rows_$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Statement.log"
done
