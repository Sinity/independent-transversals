import Audit
/-! Every declaration of the ten modules and of the audit (private and auxiliary ones included):
collect axioms, fail if anything beyond the three standard ones occurs, or if a declaration is
`unsafe`, `partial`, or an axiom. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := #[`Link, `Bounds, `MeanA, `HiddenA, `System, `Forest, `WeightB, `Forests, `Main, `Target, `Audit]
  let ok := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  let mut bad := #[]
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    let names := (env.header.moduleData[i.toNat]!).constNames
    let mut n := 0
    for c in names do
      let some info := env.find? c | throwError "missing {c}"
      n := n + 1
      if info.isUnsafe || info.isPartial || info matches .axiomInfo _ then bad := bad.push c
      let ax ← liftCoreM (collectAxioms c)
      unless ax.all ok.contains do bad := bad.push c
    logInfo m!"{m}: {n} constants"
    total := total + n
  unless bad.isEmpty do throwError "BAD: {bad}"
  logInfo m!"{total} constants, axioms contained in {ok}"
