import KrakenRefinement.Programs.Defs

/-!
# `Encodable` for `keccakFFn` at its real (ELF) layout

`keccakFHost`: leanVM's program at the addresses of the LLVM-built ELF, with the outside symbols at
their ELF addresses and the ELF GOT slots (`ElfFn.host`). Every instruction has at least one ELF
byte (`keccakF_allPos`), so the layout's sizes are the ELF's; the entry label is at the ELF symbol
(`keccakF_entry`); leanVM's program sits in the host program at a fixed offset
(`keccakF_code_infix`); every instruction encodes with the default hint to exactly its ELF bytes
(`keccakF_check`, by `decide +kernel`), hence `keccakF_encodable`; no two code bytes collide
(`keccakF_codeConsistent`).
-/

namespace KrakenRefinement.Programs

theorem keccakF_noWrap : keccakFFn.NoWrap := by decide +kernel

/-- The `Host` of `keccakFFn` at its ELF layout. -/
@[instance_reducible] def keccakFHost : Host := keccakFFn.host keccakF_noWrap

theorem keccakF_allPos : keccakFFn.allPos = true := by decide +kernel

theorem keccakF_entry : keccakFFn.labels.label keccakFFn.entry = .ofNat keccakFFn.start := by decide +kernel

theorem keccakF_check : keccakFFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 23. -/
theorem keccakF_code_infix : keccakFFn.code.IsInfixAt keccakFFn.prog 23 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem keccakF_encodable : @Encodable keccakFHost Enc.enc (fun _ => {}) :=
  keccakFFn.encodable keccakF_noWrap keccakF_check

/-- No two code bytes collide (needed by `RTotalStatement`), for any hints. -/
theorem keccakF_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent keccakFHost Enc.enc hints :=
  keccakFFn.codeConsistent keccakF_noWrap hints

end KrakenRefinement.Programs
