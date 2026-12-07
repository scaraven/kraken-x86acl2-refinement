import KrakenRefinement.Programs.Defs

/-!
# `Encodable` for `memcpyFn` at its real (ELF) layout

`memcpyHost`: leanVM's program at the addresses of the LLVM-built ELF, with the outside symbols at
their ELF addresses and the ELF GOT slots (`ElfFn.host`). Every instruction has at least one ELF
byte (`memcpy_allPos`), so the layout's sizes are the ELF's; the entry label is at the ELF symbol
(`memcpy_entry`); leanVM's program sits in the host program at a fixed offset
(`memcpy_code_infix`); every instruction encodes with the default hint to exactly its ELF bytes
(`memcpy_check`, by `decide +kernel`), hence `memcpy_encodable`; no two code bytes collide
(`memcpy_codeConsistent`).
-/

namespace KrakenRefinement.Programs

theorem memcpy_noWrap : memcpyFn.NoWrap := by decide +kernel

/-- The `Host` of `memcpyFn` at its ELF layout. -/
@[instance_reducible] def memcpyHost : Host := memcpyFn.host memcpy_noWrap

theorem memcpy_allPos : memcpyFn.allPos = true := by decide +kernel

theorem memcpy_entry : memcpyFn.labels.label memcpyFn.entry = .ofNat memcpyFn.start := by decide +kernel

theorem memcpy_check : memcpyFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 7. -/
theorem memcpy_code_infix : memcpyFn.code.IsInfixAt memcpyFn.prog 7 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem memcpy_encodable : @Encodable memcpyHost Enc.enc (fun _ => {}) :=
  memcpyFn.encodable memcpy_noWrap memcpy_check

/-- No two code bytes collide (needed by `RTotalStatement`), for any hints. -/
theorem memcpy_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent memcpyHost Enc.enc hints :=
  memcpyFn.codeConsistent memcpy_noWrap hints

/-- Negative control: with the last byte of the first ELF instruction flipped (`48 89 f8` to
`48 89 f9`, `movq %rdi, %rcx`), the check fails. -/
theorem memcpy_check_corrupt :
    { memcpyFn with insns := (0x2015e0, [0x48, 0x89, 0xf9]) :: memcpyFn.insns.tail }.check =
      false := by
  decide +kernel

end KrakenRefinement.Programs
