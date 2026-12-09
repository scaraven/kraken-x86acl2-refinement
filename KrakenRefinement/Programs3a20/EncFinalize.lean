import KrakenRefinement.Programs3a20.Census
import KrakenRefinement.Programs.ProgInHost

/-!
# `Encodable` for Hasher::finalize (leanVM 3a2085219b) in its own host, at the leanVM-built ELF layout

`finalizeHost`: leanVM's program at the addresses of the ELF built by leanVM's own link recipe, with
the outside symbols at their ELF addresses and the ELF's GOT slots (`ElfFn.host`). Every
instruction has at least one ELF byte (`finalize_allPos`, so no zero-byte `.align` and the layout's
sizes are the ELF's); the entry label is at the ELF symbol (`finalize_entry`); the program sits in the
host program at a fixed offset (`finalize_code_infix`); every instruction encodes with the default
hint to exactly its ELF bytes (`finalize_check`, by `decide +kernel`), hence `finalize_encodable`; no two
code bytes collide (`finalize_codeConsistent`); the host program is in `S_xmss` (`finalizeHost_progIn`).
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Programs KrakenRefinement.Sim

theorem finalize_wf : finalizeFn.WF := by decide +kernel

/-- The `Host` of `finalizeFn` at its ELF layout. -/
@[instance_reducible] def finalizeHost : Host := finalizeFn.host finalize_wf

theorem finalize_allPos : finalizeFn.allPos = true := by decide +kernel

theorem finalize_entry :
    finalizeFn.labels.label? finalizeFn.entry = some (.ofNat finalizeFn.start) := by
  decide +kernel

theorem finalize_check : finalizeFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 23. -/
theorem finalize_code_infix : finalizeFn.code.IsInfixAt finalizeFn.prog 23 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem finalize_encodable : @Encodable finalizeHost Enc.enc (fun _ => {}) :=
  finalizeFn.encodable finalize_wf finalize_check

/-- No two code bytes collide, for any hints. -/
theorem finalize_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent finalizeHost Enc.enc hints :=
  finalizeFn.codeConsistent finalize_wf hints

/-- The program of `finalizeHost` is in `S_xmss`. -/
theorem finalizeHost_progIn : ProgIn S_xmss (letI := finalizeHost; Host.prog) := by
  rw [show (letI := finalizeHost; Host.prog) = finalizeFn.prog from finalizeFn.host_prog finalize_wf]
  exact finalizeFn.progIn_prog finalize_progIn

end KrakenRefinement.Programs3a20
