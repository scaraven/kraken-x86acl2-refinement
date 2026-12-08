import KrakenRefinement.Programs3a20.Census
import KrakenRefinement.Programs.ProgInHost

/-!
# `Encodable` for Hasher::update (leanVM 3a2085219b) in its own host, at the leanVM-built ELF layout

`updateHost`: leanVM's program at the addresses of the ELF built by leanVM's own link recipe, with
the outside symbols at their ELF addresses and the ELF's GOT slots (`ElfFn.host`). Every
instruction has at least one ELF byte (`update_allPos`, so no zero-byte `.align` and the layout's
sizes are the ELF's); the entry label is at the ELF symbol (`update_entry`); the program sits in the
host program at a fixed offset (`update_code_infix`); every instruction encodes with the default
hint to exactly its ELF bytes (`update_check`, by `decide +kernel`), hence `update_encodable`; no two
code bytes collide (`update_codeConsistent`); the host program is in `S_xmss` (`updateHost_progIn`).
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Programs KrakenRefinement.Sim

theorem update_noWrap : updateFn.NoWrap := by decide +kernel

/-- The `Host` of `updateFn` at its ELF layout. -/
@[instance_reducible] def updateHost : Host := updateFn.host update_noWrap

theorem update_allPos : updateFn.allPos = true := by decide +kernel

theorem update_entry : updateFn.labels.label updateFn.entry = .ofNat updateFn.start := by decide +kernel

theorem update_check : updateFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 21. -/
theorem update_code_infix : updateFn.code.IsInfixAt updateFn.prog 21 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem update_encodable : @Encodable updateHost Enc.enc (fun _ => {}) :=
  updateFn.encodable update_noWrap update_check

/-- No two code bytes collide, for any hints. -/
theorem update_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent updateHost Enc.enc hints :=
  updateFn.codeConsistent update_noWrap hints

/-- The program of `updateHost` is in `S_xmss`. -/
theorem updateHost_progIn : ProgIn S_xmss (letI := updateHost; Host.prog) := by
  rw [show (letI := updateHost; Host.prog) = updateFn.prog from updateFn.host_prog update_noWrap]
  exact updateFn.progIn_prog update_progIn

end KrakenRefinement.Programs3a20
