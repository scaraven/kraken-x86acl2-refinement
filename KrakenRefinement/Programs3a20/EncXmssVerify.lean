import KrakenRefinement.Programs3a20.Census
import KrakenRefinement.Programs.ProgInHost

/-!
# `Encodable` for xmss_verify (leanVM 3a2085219b) in its own host, at the leanVM-built ELF layout

`xmssVerifyHost`: leanVM's program at the addresses of the ELF built by leanVM's own link recipe, with
the outside symbols at their ELF addresses and the ELF's GOT slots (`ElfFn.host`). Every
instruction has at least one ELF byte (`xmssVerify_allPos`, so no zero-byte `.align` and the layout's
sizes are the ELF's); the entry label is at the ELF symbol (`xmssVerify_entry`); the program sits in the
host program at a fixed offset (`xmssVerify_code_infix`); every instruction encodes with the default
hint to exactly its ELF bytes (`xmssVerify_check`, by `decide +kernel`), hence `xmssVerify_encodable`; no two
code bytes collide (`xmssVerify_codeConsistent`); the host program is in `S_xmss3a20` (`xmssVerifyHost_progIn`).
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Programs KrakenRefinement.Sim

theorem xmssVerify_noWrap : xmssVerifyFn.NoWrap := by decide +kernel

/-- The `Host` of `xmssVerifyFn` at its ELF layout. -/
@[instance_reducible] def xmssVerifyHost : Host := xmssVerifyFn.host xmssVerify_noWrap

theorem xmssVerify_allPos : xmssVerifyFn.allPos = true := by decide +kernel

theorem xmssVerify_entry : xmssVerifyFn.labels.label xmssVerifyFn.entry = .ofNat xmssVerifyFn.start := by decide +kernel

theorem xmssVerify_check : xmssVerifyFn.check = true := by decide +kernel

/-- leanVM's program sits in the host program at offset 13. -/
theorem xmssVerify_code_infix : xmssVerifyFn.code.IsInfixAt xmssVerifyFn.prog 13 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

theorem xmssVerify_encodable : @Encodable xmssVerifyHost Enc.enc (fun _ => {}) :=
  xmssVerifyFn.encodable xmssVerify_noWrap xmssVerify_check

/-- No two code bytes collide, for any hints. -/
theorem xmssVerify_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent xmssVerifyHost Enc.enc hints :=
  xmssVerifyFn.codeConsistent xmssVerify_noWrap hints

/-- The program of `xmssVerifyHost` is in `S_xmss3a20`. -/
theorem xmssVerifyHost_progIn : ProgIn S_xmss3a20 (letI := xmssVerifyHost; Host.prog) := by
  rw [show (letI := xmssVerifyHost; Host.prog) = xmssVerifyFn.prog from xmssVerifyFn.host_prog xmssVerify_noWrap]
  exact xmssVerifyFn.progIn_prog xmssVerify_progIn

end KrakenRefinement.Programs3a20

namespace KrakenRefinement.Programs3a20

/-- Negative control on the new form: with the last immediate byte of the `MovMI32` instruction
at `0x204e71` flipped (`c7 84 24 3c 05 00 00 00 00 00 0c` to `... 0d`, `movl $0xd000000,
0x53c(%rsp)`), the check fails. -/
theorem xmssVerify_check_corrupt :
    { xmssVerifyFn with
      insns := xmssVerifyFn.insns.map fun (a, bs) =>
        if a = 0x204e71 then (a, [0xc7, 0x84, 0x24, 0x3c, 0x05, 0, 0, 0, 0, 0, 0x0d]) else (a, bs) }.check =
      false := by
  decide +kernel

end KrakenRefinement.Programs3a20
