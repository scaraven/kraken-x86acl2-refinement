import KrakenRefinement.Programs.Defs

/-!
# `Encodable` for `memsetFn` at its real (ELF) layout

`memsetHost`: leanVM's program at the addresses of the LLVM-built ELF, with the outside symbols at
their ELF addresses and the ELF GOT slots (`ElfFn.host`). Every instruction has at least one ELF
byte (`memset_allPos`), so the layout's sizes are the ELF's; the entry label is at the ELF symbol
(`memset_entry`); leanVM's program sits in the host program at a fixed offset
(`memset_code_infix`); every instruction encodes with the default hint to exactly its ELF bytes
(`memset_check`, by `decide +kernel`), hence `memset_encodable`; no two code bytes collide
(`memset_codeConsistent`).
-/

namespace KrakenRefinement.Programs

theorem memset_noWrap : memsetFn.NoWrap := by decide +kernel

/-- The `Host` of `memsetFn` at its ELF layout. -/
@[instance_reducible] def memsetHost : Host := memsetFn.host memset_noWrap

theorem memset_allPos : memsetFn.allPos = true := by decide +kernel

theorem memset_entry : memsetFn.labels.label memsetFn.entry = .ofNat memsetFn.start := by decide +kernel

theorem memset_check : memsetFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 9. -/
theorem memset_code_infix : memsetFn.code.IsInfixAt memsetFn.prog 9 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem memset_encodable : @Encodable memsetHost Enc.enc (fun _ => {}) :=
  memsetFn.encodable memset_noWrap memset_check

/-- No two code bytes collide (needed by `RTotalStatement`), for any hints. -/
theorem memset_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent memsetHost Enc.enc hints :=
  memsetFn.codeConsistent memset_noWrap hints

end KrakenRefinement.Programs
