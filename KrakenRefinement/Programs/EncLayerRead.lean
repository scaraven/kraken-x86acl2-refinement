import KrakenRefinement.Programs.Defs

/-!
# `Encodable` for `layerReadFn` at its real (ELF) layout

`layerReadHost`: leanVM's program at the addresses of the LLVM-built ELF, with the outside symbols at
their ELF addresses and the ELF GOT slots (`ElfFn.host`). Every instruction has at least one ELF
byte (`layerRead_allPos`), so the layout's sizes are the ELF's; the entry label is at the ELF symbol
(`layerRead_entry`); leanVM's program sits in the host program at a fixed offset
(`layerRead_code_infix`); every instruction encodes with the default hint to exactly its ELF bytes
(`layerRead_check`, by `decide +kernel`), hence `layerRead_encodable`; no two code bytes collide
(`layerRead_codeConsistent`).
-/

namespace KrakenRefinement.Programs

theorem layerRead_noWrap : layerReadFn.NoWrap := by decide +kernel

/-- The `Host` of `layerReadFn` at its ELF layout. -/
@[instance_reducible] def layerReadHost : Host := layerReadFn.host layerRead_noWrap

theorem layerRead_allPos : layerReadFn.allPos = true := by decide +kernel

theorem layerRead_entry : layerReadFn.labels.label layerReadFn.entry = .ofNat layerReadFn.start := by decide +kernel

theorem layerRead_check : layerReadFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 29. -/
theorem layerRead_code_infix : layerReadFn.code.IsInfixAt layerReadFn.prog 29 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem layerRead_encodable : @Encodable layerReadHost Enc.enc (fun _ => {}) :=
  layerReadFn.encodable layerRead_noWrap layerRead_check

/-- No two code bytes collide (needed by `RTotalStatement`), for any hints. -/
theorem layerRead_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent layerReadHost Enc.enc hints :=
  layerReadFn.codeConsistent layerRead_noWrap hints

end KrakenRefinement.Programs
