import KrakenRefinement.Programs.Defs

/-!
# `Encodable` for `finalizeFn` at its real (ELF) layout

`finalizeHost`: leanVM's program at the addresses of the LLVM-built ELF, with the outside symbols at
their ELF addresses and the ELF GOT slots (`ElfFn.host`). Every instruction has at least one ELF
byte (`finalize_allPos`), so the layout's sizes are the ELF's; the entry label is at the ELF symbol
(`finalize_entry`); every instruction encodes with the default hint to exactly its ELF bytes
(`finalize_check`, by `decide +kernel`), hence `finalize_encodable`; no two code bytes collide
(`finalize_codeConsistent`).
-/

namespace KrakenRefinement.Programs

theorem finalize_noWrap : finalizeFn.NoWrap := by decide +kernel

/-- The `Host` of `finalizeFn` at its ELF layout. -/
@[instance_reducible] def finalizeHost : Host := finalizeFn.host finalize_noWrap

theorem finalize_allPos : finalizeFn.allPos = true := by decide +kernel

theorem finalize_entry : finalizeFn.labels.label finalizeFn.entry = .ofNat finalizeFn.start := by decide +kernel

theorem finalize_check : finalizeFn.check = true := by decide +kernel

theorem finalize_encodable : @Encodable finalizeHost Enc.enc (fun _ => {}) :=
  finalizeFn.encodable finalize_noWrap finalize_check

/-- No two code bytes collide (needed by `RTotalStatement`), for any hints. -/
theorem finalize_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent finalizeHost Enc.enc hints :=
  finalizeFn.codeConsistent finalize_noWrap hints

end KrakenRefinement.Programs
