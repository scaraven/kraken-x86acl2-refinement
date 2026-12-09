import KrakenRefinement.Ext.Rmw
import KrakenRefinement.Sim.Forms.Rmw.SoundShift

/-!
# Stage S4 (read-modify-write): the group-2 batch in `S_ext`, and its classifier

* `rmwShift_le_ext`: `S_rmwShift ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwShift`: `ProgIn S_ext p` from the Boolean classifier `rmwShiftB`;
* `rmwShiftProg`: 8 instructions, each of the seven operations at least once, both widths, every
  count kind (`1`, `imm8`, `cl`), operands `[b]`, `[b + d8]`, `[b + x*s + d]`, bases `rsp`,
  `rbp`, `r13`, `r12`. `rmwShiftProg_classified` checks it by kernel evaluation;
  `rmwShiftB_rejects` checks that the classifier rejects neighbouring forms outside the batch.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwShift` is contained in `S_ext`. -/
theorem rmwShift_le_ext : ∀ i, S_rmwShift i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwShift {p : Program} (h : allInstrs rmwShiftB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwShift_le_ext (progIn_of_all (fun _ => rmwShiftB_sound) h)

/-- 8 instructions of `S_rmwShift`. -/
def rmwShiftProg : Program :=
  [.instr (.regular .W64 .W32 (.shl (.mem (rmwM .rsi none 0)) (.imm8 (.int64 4)))),
   .instr (.regular .W64 .W64 (.rol (.mem (rmwM .rdi (some ⟨.rcx, .W32⟩) 8)) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W32 (.sar (.mem (rmwM .rbx none (-4))) .cl)),
   .instr (.regular .W64 .W64 (.rcr (.mem (rmwM .r12 (some ⟨.rdx, .W64⟩) 0x100))
     (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W64 (.shr (.mem (rmwM .rsp none 8)) .cl)),
   .instr (.regular .W64 .W32 (.ror (.mem (rmwM .rbp none 0)) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W32 (.rcl (.mem (rmwM .r13 none 0)) .cl)),
   .instr (.regular .W64 .W64 (.shl (.mem (rmwM .rbx (some ⟨.rcx, .W8⟩) 0x7f))
     (.imm8 (.int64 63))))]

/-- The classifier accepts every instruction of `rmwShiftProg`. -/
theorem rmwShiftProg_classified : allInstrs rmwShiftB rmwShiftProg = true := by decide +kernel

theorem rmwShiftProg_progIn : ProgIn S_ext rmwShiftProg :=
  progIn_ext_of_rmwShift rmwShiftProg_classified

/-- The classifier rejects neighbouring forms outside the batch: widths 8 and 16, address size
32, rip-relative and base-less operands, register forms, `shld` on memory. -/
theorem rmwShiftB_rejects :
    [Instr.regular .W64 .W8 (.shl (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W16 (.rol (.mem (rmwM .rsi none 0)) (.imm8 (.int64 1))),
     .regular .W32 .W32 (.sar (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W32 (.shr (.mem ⟨some .rip, none, .int64 0⟩) .cl),
     .regular .W64 .W64 (.rcl (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0⟩) .cl),
     .regular .W64 .W32 (.shl (.reg (.low .rax .W32)) .cl),
     .regular .W64 .W32 (.shld (.mem (rmwM .rsi none 0)) (.low .rax .W32) .cl)].all
      (fun i => !rmwShiftB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
