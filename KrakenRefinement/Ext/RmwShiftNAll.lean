import KrakenRefinement.Ext.Rmw
import KrakenRefinement.Sim.Forms.RmwShiftNAll.Sound

/-!
# Stage P4 (round 4): the narrow rotates on memory at every count, in `S_ext`

* `rmwShiftNAll_le_ext`: `S_rmwShiftNAll ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwShiftNAll`: `ProgIn S_ext p` from the Boolean classifier `rmwShiftNAllB`;
* `rmwShiftNAllProg`: 7 rotates on memory with counts stage S4 excluded (`cl`, a literal above
  the rotation width, `0x3f`), a base-less operand at address size 64 and a base register at
  address size 32; `rmwShiftNAllProg_classified` checks it by kernel evaluation;
* `rmwShiftNAllB_rejects`: the classifier rejects a `rip` base at address size 32, address size 16,
  register forms, widths 32 and 64, and the narrow shifts (accepted by `rmwShiftNB`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwShiftNAll` is contained in `S_ext`. -/
theorem rmwShiftNAll_le_ext : ∀ i, S_rmwShiftNAll i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwShiftNAll {p : Program} (h : allInstrs rmwShiftNAllB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwShiftNAll_le_ext (progIn_of_all (fun _ => rmwShiftNAllB_sound) h)

/-- 7 instructions of `S_rmwShiftNAll`. -/
def rmwShiftNAllProg : Program :=
  [.instr (.regular .W64 .W8 (.rol (.mem (rmwM .rsi none 0)) .cl)),
   .instr (.regular .W64 .W16 (.ror (.mem (rmwM .rdi none 0)) (.imm8 (.int64 17)))),
   .instr (.regular .W64 .W8 (.rcl (.mem (rmwM .rbx none 0)) (.imm8 (.int64 0x3f)))),
   .instr (.regular .W64 .W16 (.rcr (.mem (rmwM .rbp none 0)) .cl)),
   .instr (.regular .W64 .W8 (.rol (.mem ⟨none, some ⟨.rcx, .W16⟩, .int64 0x10⟩)
     (.imm8 (.int64 9)))),
   .instr (.regular .W32 .W8 (.rcl (.mem (rmwM .rsi none 0)) (.imm8 (.int64 10)))),
   .instr (.regular .W64 .W16 (.rol (.mem (rmwM .r12 (some ⟨.rdx, .W64⟩) 0x100)) .cl))]

/-- The classifier accepts every instruction of `rmwShiftNAllProg`. -/
theorem rmwShiftNAllProg_classified : allInstrs rmwShiftNAllB rmwShiftNAllProg = true := by
  decide +kernel

/-- Every instruction of `rmwShiftNAllProg` has an encoding (at 0x401000, default hint). -/
theorem rmwShiftNAllProg_encodes :
    (rmwShiftNAllProg.all fun d => match d with
      | .instr i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isSome
      | _ => true) = true := by
  decide +kernel

theorem rmwShiftNAllProg_progIn : ProgIn S_ext rmwShiftNAllProg :=
  progIn_ext_of_rmwShiftNAll rmwShiftNAllProg_classified

/-- The classifier rejects a `rip` base at address size 32, address size 16, register forms,
widths 32 and 64, and the narrow shifts. -/
theorem rmwShiftNAllB_rejects :
    [Instr.regular .W32 .W8 (.rol (.mem ⟨some .rip, none, .int64 0⟩) .cl),
     .regular .W32 .W16 (.rcr (.mem ⟨some .rip, none, .int64 0⟩) (.imm8 (.int64 3))),
     .regular .W16 .W8 (.rol (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W8 (.rol (.reg (.low .rax .W8)) .cl),
     .regular .W64 .W32 (.rol (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W64 (.rcr (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W8 (.shl (.mem (rmwM .rsi none 0)) .cl),
     .regular .W64 .W16 (.sar (.mem (rmwM .rsi none 0)) (.imm8 (.int64 3)))].all
      (fun i => !rmwShiftNAllB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
