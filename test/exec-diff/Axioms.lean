import KrakenRefinement.Exec
open Lean Elab Command

/-- Audit every constant (theorems and definitions, private ones included) declared in a
`KrakenRefinement.Exec.*` module: its axioms must be among `propext`, `Classical.choice`,
`Quot.sound`. -/
elab "#audit_exec" : command => do
  let env ← getEnv
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  let mut bad : Array Name := #[]
  for (name, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`KrakenRefinement.Exec).isPrefixOf mod then
        let axs ← liftCoreM (collectAxioms name)
        match ci with
        | .thmInfo _ => thms := thms + 1
        | _ => defs := defs + 1
        let ok := axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
        unless ok do bad := bad.push name
  logInfo m!"Exec constants audited: {thms} theorems, {defs} other; outside the standard three: {bad}"

#audit_exec
#print axioms KrakenRefinement.Exec.evalT_ok
#print axioms KrakenRefinement.Exec.directive_interp_rel
#print axioms KrakenRefinement.Exec.Witness.w_steps
#print axioms KrakenRefinement.Exec.Witness.d_fails
#print axioms KrakenRefinement.Exec.fuzzStep_leaf
#print axioms KrakenRefinement.Exec.fuzzStep_unique
#print axioms KrakenRefinement.Exec.Witness.u_step
#print axioms KrakenRefinement.Exec.fakeLayout_addrDeterminesOffset
#print axioms KrakenRefinement.Exec.evalT_none_ok_host
#print axioms KrakenRefinement.Exec.evalT_none_error_host
#print axioms KrakenRefinement.Exec.Witness.f_steps
#print axioms KrakenRefinement.Exec.Witness.f_none_steps
#print axioms KrakenRefinement.Exec.Witness.f_step
#print axioms KrakenRefinement.Exec.Witness.t_leaf
