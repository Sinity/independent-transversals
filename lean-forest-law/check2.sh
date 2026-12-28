#!/usr/bin/env bash
# Second checks on the oleans kept by  KEEP=FILE bash replay.sh PROJECT
#   bash check2.sh PROJECT BUILD   statement audit, axiom sweep, leanchecker, nanoda
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); project=$(cd "$1" && pwd); build=$(cd "$2" && pwd)
bin=$(lean --print-prefix)/bin
LEAN_PATH="$build:$(cd "$project" && lake env printenv LEAN_PATH)"; export LEAN_PATH
rc=0; run() { echo "== $1"; shift; local s=$SECONDS; "$@" 2>&1; local r=$?; echo "-- exit $r, $((SECONDS-s)) s"; [[ $r == 0 ]] || rc=1; }
mods=(Link Bounds MeanA HiddenA System Forest WeightB Forests Main Target Audit)
thms=(Thick.forest_law_mass Thick.mass_law Thick.forest_law_weighted Thick.forest_law Thick.card_restrictions
  Thick.card_transversals Thick.thick_of_process Audit.forest_theorem Audit.empty_energy Audit.stitch_theorem)
cd "$here/lean"
run "Audit" lean -j1 -o "$build/Audit.olean" Audit.lean
run "Axioms" lean -j1 "$here/Axioms.lean"
run "leanchecker ${mods[*]}" "$bin/leanchecker" "${mods[@]}"
cat > "$build/nanoda.json" <<J
{"use_stdin": true, "num_threads": 1, "stack_size_bytes": 1073741824,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "pp_to_stdout": true, "print_success_message": true}
J
nano() { "$bin/leanexport" "${mods[@]}" -- "${thms[@]}" | "$bin/nanoda_bin" "$build/nanoda.json"; }
run "nanoda, closure of ${thms[*]}" nano
[[ $rc == 0 ]] && echo "ALL SECOND CHECKS PASSED"; exit $rc
