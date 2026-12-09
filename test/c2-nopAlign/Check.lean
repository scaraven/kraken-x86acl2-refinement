import KrakenRefinement.Sim.Forms.NopAlign.Sound
open Lean Elab Command KrakenRefinement KrakenRefinement.Sim.NopAlign

/-!
# B6 `NopAlign`: axiom audit and encoder examples

Run from the repository root: `timeout 900 lake env lean test/c2-nopAlign/Check.lean`.
-/

/-- Every constant declared in a `KrakenRefinement.{Sim,Model}.Forms.NopAlign*` module must
depend only on `propext`, `Classical.choice`, `Quot.sound`. -/
elab "#audit_nopAlign" : command => do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`KrakenRefinement.Sim.Forms.NopAlign).isPrefixOf mod ||
          (`KrakenRefinement.Model.Forms.NopAlign).isPrefixOf mod then
        n := n + 1
        let axs ← liftCoreM (collectAxioms name)
        unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
          bad := bad.push name
  logInfo m!"NopAlign constants audited: {n}; outside the standard three: {bad}"

#audit_nopAlign
#print axioms instrSim_nopAlign
#print axioms nopAlignB_sound
#print axioms KrakenRefinement.Model.NopAlign.nops_run

/-- The census row `memset` index 9 (GNU as, address 0x4010d3, 13 bytes): an 11-byte and a
2-byte NOP. -/
example : S_nopAlign (.regular .W64 .W64 (.nopalign 16 none)) ∧
    Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x4010d3 13 { nops := .gnu }
      (.regular .W64 .W64 (.nopalign 16 none)) =
      some [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x90] :=
  ⟨⟨_, _, _, rfl⟩, by decide +kernel⟩

/-- LLVM style, 15 bytes: a 10-byte and a 5-byte NOP. -/
example : Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401001 15 {}
      (.regular .W64 .W64 (.nopalign 16 none)) =
      some [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x0f, 0x1f, 0x44, 0x00, 0x00] := by decide +kernel

/-- An aligned address gives no bytes: `Encodable` fails there, checked here for layout size 1
(every size ≥ 1 follows from `length_nops`, not shown by this example). -/
example : Enc.encode ⟨fun _ => some 0, fun _ => some 0⟩ 0x401000 1 {}
    (.regular .W64 .W64 (.nopalign 16 none)) = none := by decide +kernel

/-- A fill byte is outside the predicate (issue I-4). -/
example : nopAlignB (.regular .W64 .W64 (.nopalign 16 (some 0x90))) = false := rfl
