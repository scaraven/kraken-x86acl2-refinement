import KrakenRefinement.Programs3a20.Census
import KrakenRefinement.Programs.ProgInHost

/-!
# `Encodable` for keccak_f (leanVM 3a2085219b) in its own host, at the leanVM-built ELF layout

`keccakFHost`: leanVM's program at the addresses of the ELF built by leanVM's own link recipe, with
the outside symbols at their ELF addresses and the ELF's GOT slots (`ElfFn.host`). Every
instruction has at least one ELF byte (`keccakF_allPos`, so no zero-byte `.align` and the layout's
sizes are the ELF's); the entry label is at the ELF symbol (`keccakF_entry`); the program sits in the
host program at a fixed offset (`keccakF_code_infix`); every instruction encodes with the default
hint to exactly its ELF bytes (`keccakF_check`, by `decide +kernel`), hence `keccakF_encodable`; no two
code bytes collide (`keccakF_codeConsistent`); the host program is in `S_xmss` (`keccakFHost_progIn`).
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Programs KrakenRefinement.Sim

theorem keccakF_noWrap : keccakFFn.NoWrap := by decide +kernel

/-- The `Host` of `keccakFFn` at its ELF layout. -/
@[instance_reducible] def keccakFHost : Host := keccakFFn.host keccakF_noWrap

theorem keccakF_allPos : keccakFFn.allPos = true := by decide +kernel

theorem keccakF_entry : keccakFFn.labels.label keccakFFn.entry = .ofNat keccakFFn.start := by decide +kernel

theorem keccakF_check : keccakFFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 19. -/
theorem keccakF_code_infix : keccakFFn.code.IsInfixAt keccakFFn.prog 19 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem keccakF_encodable : @Encodable keccakFHost Enc.enc (fun _ => {}) :=
  keccakFFn.encodable keccakF_noWrap keccakF_check

/-- No two code bytes collide, for any hints. -/
theorem keccakF_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent keccakFHost Enc.enc hints :=
  keccakFFn.codeConsistent keccakF_noWrap hints

/-- The program of `keccakFHost` is in `S_xmss`. -/
theorem keccakFHost_progIn : ProgIn S_xmss (letI := keccakFHost; Host.prog) := by
  rw [show (letI := keccakFHost; Host.prog) = keccakFFn.prog from keccakFFn.host_prog keccakF_noWrap]
  exact keccakFFn.progIn_prog keccakF_progIn

end KrakenRefinement.Programs3a20
