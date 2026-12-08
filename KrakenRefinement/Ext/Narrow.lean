import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Narrow.Sound

/-!
# Stage E8 (`Narrow`): the batch in `S_ext`, and its classifier on a test program

* `narrow_le_ext`: `S_narrow ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_narrow`: `ProgIn S_ext p` from the Boolean classifier `narrowB`;
* `narrowProg`: 22 instructions, one for each (operation, width) form of the batch (the seven
  binary operations in their register-register form and the four unary ones, at W8 and W16),
  with high-byte registers (`ah ch dh bh`), REX-only byte registers (`sil`, `dil`) and extended
  registers (`r8w`, `r9w`, `r10b`, `r11w`, `r12w`, `r13w`); `narrowProg_classified` checks it by
  kernel evaluation and `narrowB_rejects` checks that the classifier rejects neighbouring forms
  outside the batch (memory operands, immediates, 32/64-bit widths, `adc`, `mul`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Narrow.Classify

/-- The batch `S_narrow` is contained in `S_ext`. -/
theorem narrow_le_ext : ∀ i, S_narrow i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_narrow {p : Program} (h : allInstrs narrowB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono narrow_le_ext (progIn_of_all (fun _ => narrowB_sound) h)

/-- 22 instructions of `S_narrow`, one per (operation, width). -/
def narrowProg : Program :=
  [.instr (.regular .W64 .W8 (.add (.reg .ah) (.regOrMem (.reg (.low .rbx .W8))))),
   .instr (.regular .W64 .W16 (.sub (.reg (.low .rcx .W16)) (.regOrMem (.reg (.low .r9 .W16))))),
   .instr (.regular .W64 .W8 (.test (.reg .dh) (.regOrMem (.reg .ch)))),
   .instr (.regular .W64 .W8 (.xor (.reg (.low .rsi .W8)) (.regOrMem (.reg (.low .r10 .W8))))),
   .instr (.regular .W64 .W8 (.inc (.reg .bh))),
   .instr (.regular .W64 .W16 (.neg (.reg (.low .rax .W16)))),
   .instr (.regular .W64 .W16 (.not (.reg (.low .r12 .W16)))),
   .instr (.regular .W64 .W8 (.dec (.reg (.low .rdi .W8)))),
   .instr (.regular .W64 .W8 (.or (.reg (.low .rax .W8)) (.regOrMem (.reg .ch)))),
   .instr (.regular .W64 .W16 (.and (.reg (.low .r8 .W16)) (.regOrMem (.reg (.low .rdx .W16))))),
   .instr (.regular .W64 .W8 (.cmp (.reg .bh) (.regOrMem (.reg .ah)))),
   .instr (.regular .W64 .W16 (.add (.reg (.low .rax .W16)) (.regOrMem (.reg (.low .rdx .W16))))),
   .instr (.regular .W64 .W8 (.sub (.reg .ch) (.regOrMem (.reg .dh)))),
   .instr (.regular .W64 .W16
     (.test (.reg (.low .r13 .W16)) (.regOrMem (.reg (.low .rbx .W16))))),
   .instr (.regular .W64 .W16 (.xor (.reg (.low .rax .W16)) (.regOrMem (.reg (.low .rax .W16))))),
   .instr (.regular .W64 .W16 (.or (.reg (.low .r8 .W16)) (.regOrMem (.reg (.low .rbx .W16))))),
   .instr (.regular .W64 .W8 (.and (.reg .ah) (.regOrMem (.reg .bh)))),
   .instr (.regular .W64 .W16 (.cmp (.reg (.low .r11 .W16)) (.regOrMem (.reg (.low .rcx .W16))))),
   .instr (.regular .W64 .W16 (.inc (.reg (.low .rax .W16)))),
   .instr (.regular .W64 .W8 (.neg (.reg .dh))),
   .instr (.regular .W64 .W8 (.not (.reg .ch))),
   .instr (.regular .W64 .W16 (.dec (.reg (.low .rcx .W16))))]

/-- The classifier accepts every instruction of `narrowProg` (and none is `pop rsp`). -/
theorem narrowProg_classified : allInstrs narrowB narrowProg = true := by decide +kernel

theorem narrowProg_progIn : ProgIn S_ext narrowProg :=
  progIn_ext_of_narrow narrowProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem narrowB_rejects :
    [Instr.regular .W64 .W8 (.add (.reg .ah) (.imm (.int64 1))),
     .regular .W64 .W16 (.sub (.reg (.low .rax .W16)) (.regOrMem (.mem ⟨some (.reg .rsp), none,
       .int64 8⟩))),
     .regular .W64 .W8 (.and (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (.regOrMem (.reg .ah))),
     .regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rbx .W32)))),
     .regular .W64 .W64 (.inc (.reg (.low .rax .W64))),
     .regular .W64 .W8 (.not (.mem ⟨some (.reg .rsp), none, .int64 8⟩)),
     .regular .W64 .W8 (.adc (.reg .ah) (.regOrMem (.reg .bh))),
     .regular .W64 .W8 (.mul (.reg .ah))].all (fun i => !narrowB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
