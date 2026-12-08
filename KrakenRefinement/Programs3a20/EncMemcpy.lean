import KrakenRefinement.Programs3a20.Census
import KrakenRefinement.Programs.ProgInHost

/-!
# `Encodable` for memcpy (leanVM 3a2085219b) in its own host, at the leanVM-built ELF layout

`memcpyHost`: leanVM's program at the addresses of the ELF built by leanVM's own link recipe, with
the outside symbols at their ELF addresses and the ELF's GOT slots (`ElfFn.host`). Every
instruction has at least one ELF byte (`memcpy_allPos`, so no zero-byte `.align` and the layout's
sizes are the ELF's); the entry label is at the ELF symbol (`memcpy_entry`); the program sits in the
host program at a fixed offset (`memcpy_code_infix`); every instruction encodes with the default
hint to exactly its ELF bytes (`memcpy_check`, by `decide +kernel`), hence `memcpy_encodable`; no two
code bytes collide (`memcpy_codeConsistent`); the host program is in `S_xmss` (`memcpyHost_progIn`).
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Programs KrakenRefinement.Sim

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

/-- No two code bytes collide, for any hints. -/
theorem memcpy_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent memcpyHost Enc.enc hints :=
  memcpyFn.codeConsistent memcpy_noWrap hints

/-- The program of `memcpyHost` is in `S_xmss`. -/
theorem memcpyHost_progIn : ProgIn S_xmss (letI := memcpyHost; Host.prog) := by
  rw [show (letI := memcpyHost; Host.prog) = memcpyFn.prog from memcpyFn.host_prog memcpy_noWrap]
  exact memcpyFn.progIn_prog memcpy_progIn

end KrakenRefinement.Programs3a20
