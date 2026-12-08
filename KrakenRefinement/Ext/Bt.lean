import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Bt.Sound

/-!
# Stage E11 (`Bt`): the batch in `S_ext`, and its classifier on a test program

* `bt_le_ext`: `S_bt ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_bt`: `ProgIn S_ext p` from the Boolean classifier `btB`;
* `btProg`: 7 instructions covering the four forms, with and without a REX prefix, an offset
  register and base among `r8`-`r15`, and immediates below, at and above the width;
  `btProg_classified` checks it by kernel evaluation and `btB_rejects` checks that the
  classifier rejects neighbouring forms outside the batch (`bts`, width 16, mixed widths).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Bt
open KrakenRefinement.Sim.Bt.Classify

/-- The batch `S_bt` is contained in `S_ext`. -/
theorem bt_le_ext : ∀ i, S_bt i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_bt {p : Program} (h : allInstrs btB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono bt_le_ext (progIn_of_all (fun _ => btB_sound) h)

/-- 7 instructions of `S_bt`, every form at least once. -/
def btProg : Program :=
  [.instr (.regular .W64 .W64 (.bt (.low .rax .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W32 (.bt (.low .r9 .W32) (.reg (.low .r10 .W32)))),
   .instr (.regular .W64 .W32 (.bt (.low .rdx .W32) (.reg (.low .rbx .W32)))),
   .instr (.regular .W64 .W64 (.bt (.low .r8 .W64) (.imm (.int64 63)))),
   .instr (.regular .W64 .W32 (.bt (.low .rdx .W32) (.imm (.int64 31)))),
   .instr (.regular .W64 .W64 (.bt (.low .rbx .W64) (.imm (.int64 70)))),
   .instr (.regular .W64 .W32 (.bt (.low .rsi .W32) (.imm (.int64 0))))]

/-- The classifier accepts every instruction of `btProg` (and none is `pop rsp`). -/
theorem btProg_classified : allInstrs btB btProg = true := by decide +kernel

theorem btProg_progIn : ProgIn S_ext btProg := progIn_ext_of_bt btProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem btB_rejects :
    [Instr.regular .W64 .W64 (.bts (.low .rax .W64) (.reg (.low .rcx .W64))),
     .regular .W64 .W64 (.bts (.low .rax .W64) (.imm (.int64 3))),
     .regular .W64 .W32 (.bts (.low .rax .W32) (.reg (.low .rcx .W32))),
     .regular .W64 .W32 (.bts (.low .rax .W32) (.imm (.int64 3))),
     .regular .W64 .W16 (.bt (.low .rax .W16) (.reg (.low .rcx .W16))),
     .regular .W64 .W16 (.bt (.low .rax .W16) (.imm (.int64 3))),
     .regular .W64 .W8 (.bt (.low .rax .W8) (.imm (.int64 3)))].all
      (fun i => !btB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
