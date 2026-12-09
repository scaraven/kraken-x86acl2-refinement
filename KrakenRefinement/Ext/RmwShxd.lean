import KrakenRefinement.Ext.Rmw
import KrakenRefinement.Sim.Forms.Rmw.SoundShxd

/-!
# Stage S4b (read-modify-write): the `shld`/`shrd` memory batch in `S_ext`, and its classifier

* `rmwShxd_le_ext`: `S_rmwShxd ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwShxd`: `ProgIn S_ext p` from the Boolean classifier `rmwShxdB`;
* `rmwShxdProg`: 8 instructions, one per cell (`shld`/`shrd` × 32/64 bits × `imm8`/`cl`), counts
  4, 31, 63 and 255 (masked to 63), operands `[b]`, `[b + d8]`, `[b + x*s + d]` with scales 1, 4
  and 8, bases `rsi`, `rdi`, `r12`, `rsp`, `rbp`, `r13`, `rbx`, sources up to `r15`.
  `rmwShxdProg_classified` checks it by kernel evaluation; `rmwShxdB_rejects` checks that the
  classifier rejects neighbouring forms outside the batch.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwShxd` is contained in `S_ext`. -/
theorem rmwShxd_le_ext : ∀ i, S_rmwShxd i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwShxd {p : Program} (h : allInstrs rmwShxdB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwShxd_le_ext (progIn_of_all (fun _ => rmwShxdB_sound) h)

/-- 8 instructions of `S_rmwShxd`, one per cell. -/
def rmwShxdProg : Program :=
  [.instr (.regular .W64 .W32 (.shld (.mem (rmwM .rsi none 0)) (.low .rax .W32)
     (.imm8 (.int64 4)))),
   .instr (.regular .W64 .W64 (.shrd (.mem (rmwM .rsi none 0)) (.low .rdx .W64) .cl)),
   .instr (.regular .W64 .W64 (.shld (.mem (rmwM .rdi (some ⟨.rcx, .W32⟩) 8)) (.low .r9 .W64)
     .cl)),
   .instr (.regular .W64 .W32 (.shrd (.mem (rmwM .r12 (some ⟨.rdx, .W64⟩) 0x100))
     (.low .r10 .W32) (.imm8 (.int64 31)))),
   .instr (.regular .W64 .W32 (.shld (.mem (rmwM .rsp none 8)) (.low .rsi .W32) .cl)),
   .instr (.regular .W64 .W64 (.shrd (.mem (rmwM .rbp none 0)) (.low .r15 .W64)
     (.imm8 (.int64 63)))),
   .instr (.regular .W64 .W64 (.shld (.mem (rmwM .r13 none 0)) (.low .rbx .W64)
     (.imm8 (.int64 255)))),
   .instr (.regular .W64 .W32 (.shrd (.mem (rmwM .rbx (some ⟨.rcx, .W8⟩) 0x7f))
     (.low .rcx .W32) .cl))]

/-- The classifier accepts every instruction of `rmwShxdProg`. -/
theorem rmwShxdProg_classified : allInstrs rmwShxdB rmwShxdProg = true := by decide +kernel

theorem rmwShxdProg_progIn : ProgIn S_ext rmwShxdProg :=
  progIn_ext_of_rmwShxd rmwShxdProg_classified

/-- The classifier rejects neighbouring forms outside the batch: width 16, address size 32,
rip-relative and base-less operands, register destinations, group-2 shifts on memory. -/
theorem rmwShxdB_rejects :
    [Instr.regular .W64 .W16 (.shld (.mem (rmwM .rsi none 0)) (.low .rax .W16) .cl),
     .regular .W64 .W16 (.shrd (.mem (rmwM .rsi none 0)) (.low .rax .W16) (.imm8 (.int64 4))),
     .regular .W32 .W32 (.shld (.mem (rmwM .rsi none 0)) (.low .rax .W32) .cl),
     .regular .W32 .W64 (.shrd (.mem (rmwM .rsi none 0)) (.low .rax .W64) .cl),
     .regular .W64 .W32 (.shrd (.mem ⟨some .rip, none, .int64 0⟩) (.low .rax .W32) .cl),
     .regular .W64 .W64 (.shld (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0⟩) (.low .rax .W64) .cl),
     .regular .W64 .W64 (.shld (.reg (.low .rbx .W64)) (.low .rax .W64) .cl),
     .regular .W64 .W32 (.shl (.mem (rmwM .rsi none 0)) .cl)].all
      (fun i => !rmwShxdB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
