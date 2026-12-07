import KrakenRefinement.Programs.Defs

/-!
# `Encodable` for `updateFn` at its real (ELF) layout

`updateHost`: leanVM's program at the addresses of the LLVM-built ELF, with the outside symbols at
their ELF addresses and the ELF GOT slots (`ElfFn.host`). Every instruction has at least one ELF
byte (`update_allPos`), so the layout's sizes are the ELF's; the entry label is at the ELF symbol
(`update_entry`); leanVM's program sits in the host program at a fixed offset
(`update_code_infix`); every instruction encodes with the default hint to exactly its ELF bytes
(`update_check`, by `decide +kernel`), hence `update_encodable`; no two code bytes collide
(`update_codeConsistent`).
-/

namespace KrakenRefinement.Programs

theorem update_noWrap : updateFn.NoWrap := by decide +kernel

/-- The `Host` of `updateFn` at its ELF layout. -/
@[instance_reducible] def updateHost : Host := updateFn.host update_noWrap

theorem update_allPos : updateFn.allPos = true := by decide +kernel

theorem update_entry : updateFn.labels.label updateFn.entry = .ofNat updateFn.start := by decide +kernel

theorem update_check : updateFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 25. -/
theorem update_code_infix : updateFn.code.IsInfixAt updateFn.prog 25 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem update_encodable : @Encodable updateHost Enc.enc (fun _ => {}) :=
  updateFn.encodable update_noWrap update_check

/-- No two code bytes collide (needed by `RTotalStatement`), for any hints. -/
theorem update_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent updateHost Enc.enc hints :=
  updateFn.codeConsistent update_noWrap hints

end KrakenRefinement.Programs
