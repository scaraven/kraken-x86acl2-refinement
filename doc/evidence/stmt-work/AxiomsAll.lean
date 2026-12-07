import KrakenRefinement.Statement
open Lean Elab Command

/-- Print the axioms of every theorem declared in a `KrakenRefinement.Statement.*` module,
private ones included. -/
elab "#audit_statement" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let mut bad : Array Name := #[]
  for (name, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if let some idx := env.getModuleIdxFor? name then
        let mod := env.header.moduleNames[idx.toNat]!
        if (`KrakenRefinement.Statement).isPrefixOf mod then
          let axs ← liftCoreM (collectAxioms name)
          count := count + 1
          let ok := axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
          logInfo m!"{name}: {axs}"
          unless ok do bad := bad.push name
  logInfo m!"theorems audited: {count}; outside the standard three: {bad}"

#audit_statement
