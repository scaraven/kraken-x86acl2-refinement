import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.NarrowShift.Sound

/-!
# Stage S6 (`NarrowShift`): the batch in `S_ext`, and its classifier on a test program

* `narrowShift_le_ext`: `S_narrowShift ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_narrowShift`: `ProgIn S_ext p` from the Boolean classifier `narrowShiftB`;
* `narrowShiftProg`: one instruction of each of the 10 forms, with registers that need no REX,
  an empty REX (`sil`) or REX.B (`r9b`, `r10w`, `r11w`), immediate counts 1 (`66 D1`), 3, 9 and
  17 (at least the width); `narrowShiftProg_classified` checks it by kernel evaluation;
* `narrowShiftB_rejects`: the classifier rejects the neighbouring forms: a high-byte register,
  a memory destination, the 32-bit forms (stage E3), `shl`/`shr r8, imm8` (stage C2's, in
  `S_xmss`) and the rotates.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.NarrowShift
open KrakenRefinement.Sim.NarrowShift.Classify

/-- The batch `S_narrowShift` is contained in `S_ext`. -/
theorem narrowShift_le_ext : ∀ i, S_narrowShift i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_narrowShift {p : Program} (h : allInstrs narrowShiftB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono narrowShift_le_ext (progIn_of_all (fun _ => narrowShiftB_sound) h)

/-- An imm8 count. -/
abbrev scnt (n : Int64) : ShiftCountExpr := .imm8 (.int64 n)

/-- One instruction of each `S_narrowShift` form. -/
def narrowShiftProg : Program :=
  [.instr (.regular .W64 .W8 (.sar (.reg (.low .rax .W8)) (scnt 3))),
   .instr (.regular .W64 .W8 (.sar (.reg (.low .rsi .W8)) .cl)),
   .instr (.regular .W64 .W8 (.shl (.reg (.low .r9 .W8)) .cl)),
   .instr (.regular .W64 .W8 (.shr (.reg (.low .rbx .W8)) .cl)),
   .instr (.regular .W64 .W16 (.sar (.reg (.low .rax .W16)) (scnt 9))),
   .instr (.regular .W64 .W16 (.sar (.reg (.low .r10 .W16)) .cl)),
   .instr (.regular .W64 .W16 (.shl (.reg (.low .rdx .W16)) (scnt 1))),
   .instr (.regular .W64 .W16 (.shl (.reg (.low .rcx .W16)) .cl)),
   .instr (.regular .W64 .W16 (.shr (.reg (.low .rsi .W16)) (scnt 17))),
   .instr (.regular .W64 .W16 (.shr (.reg (.low .r11 .W16)) .cl))]

/-- The classifier accepts every instruction of `narrowShiftProg` (and none is `pop rsp`). -/
theorem narrowShiftProg_classified : allInstrs narrowShiftB narrowShiftProg = true := by
  decide +kernel

theorem narrowShiftProg_progIn : ProgIn S_ext narrowShiftProg :=
  progIn_ext_of_narrowShift narrowShiftProg_classified

/-- The classifier rejects the neighbouring forms. -/
theorem narrowShiftB_rejects :
    [Instr.regular .W64 .W8 (.sar (.reg .ah) (scnt 1)),
     .regular .W64 .W8 (.shl (.reg .bh) .cl),
     .regular .W64 .W16 (.sar (.mem ⟨some (.reg .rsp), none, .int64 8⟩) .cl),
     .regular .W64 .W32 (.sar (.reg (.low .rax .W32)) (scnt 3)),
     .regular .W64 .W8 (.shl (.reg (.low .rax .W8)) (scnt 3)),
     .regular .W64 .W8 (.shr (.reg (.low .rax .W8)) (scnt 3)),
     .regular .W64 .W16 (.rol (.reg (.low .rax .W16)) .cl),
     .regular .W64 .W8 (.rcr (.reg (.low .rax .W8)) .cl)].all
      (fun i => !narrowShiftB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
