import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.NarrowRI.Sound

/-!
# Stage E11 (`NarrowRI`): the batch in `S_ext`, and its classifier on a test program

* `narrowRI_le_ext`: `S_narrowRI ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_narrowRI`: `ProgIn S_ext p` from the Boolean classifier `narrowRIB`;
* `narrowRIProg`: 15 instructions, one for each (operation, width) form of the batch and a second
  `test` at width 8 for the `A8` encoding, so that every encoding the encoder emits occurs: the
  accumulator forms (`04 3D 25 A8`), the general forms (`80 81 F6 F7`) and the sign-extended byte
  form at width 16 (`66 83`, also with a value in `[0xFF80, 0xFFFF]`), on high-byte registers
  (`ah bh ch dh`), REX-only byte registers (`sil`) and extended registers (`r9w r10w r11b r13w`);
  `narrowRIProg_classified` checks it by kernel evaluation and `narrowRIB_rejects` checks that the
  classifier rejects neighbouring forms outside the batch.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.Narrow.Classify

/-- The batch `S_narrowRI` is contained in `S_ext`. -/
theorem narrowRI_le_ext : ∀ i, S_narrowRI i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_narrowRI {p : Program} (h : allInstrs narrowRIB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono narrowRI_le_ext (progIn_of_all (fun _ => narrowRIB_sound) h)

/-- 15 instructions of `S_narrowRI`, at least one per (operation, width). -/
def narrowRIProg : Program :=
  [.instr (.regular .W64 .W8 (.add (.reg (.low .rax .W8)) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.or (.reg (.low .r9 .W16)) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W8 (.and (.reg .ah) (.imm (.int64 0x0F)))),
   .instr (.regular .W64 .W16 (.sub (.reg (.low .rcx .W16)) (.imm (.int64 (-3))))),
   .instr (.regular .W64 .W8 (.xor (.reg (.low .rsi .W8)) (.imm (.int64 0x80)))),
   .instr (.regular .W64 .W16 (.cmp (.reg (.low .rax .W16)) (.imm (.int64 0x1000)))),
   .instr (.regular .W64 .W8 (.test (.reg .dh) (.imm (.int64 0x40)))),
   .instr (.regular .W64 .W16 (.add (.reg (.low .r10 .W16)) (.imm (.int64 7)))),
   .instr (.regular .W64 .W8 (.or (.reg .bh) (.imm (.int64 1)))),
   .instr (.regular .W64 .W16 (.and (.reg (.low .rax .W16)) (.imm (.int64 0xFF00)))),
   .instr (.regular .W64 .W8 (.sub (.reg (.low .r11 .W8)) (.imm (.int64 0x7F)))),
   .instr (.regular .W64 .W16 (.xor (.reg (.low .rdx .W16)) (.imm (.int64 0xFFF0)))),
   .instr (.regular .W64 .W8 (.cmp (.reg .ch) (.imm (.int64 0)))),
   .instr (.regular .W64 .W16 (.test (.reg (.low .r13 .W16)) (.imm (.int64 0x8001)))),
   .instr (.regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.imm (.int64 0x81))))]

/-- The classifier accepts every instruction of `narrowRIProg` (and none is `pop rsp`). -/
theorem narrowRIProg_classified : allInstrs narrowRIB narrowRIProg = true := by decide +kernel

theorem narrowRIProg_progIn : ProgIn S_ext narrowRIProg :=
  progIn_ext_of_narrowRI narrowRIProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem narrowRIB_rejects :
    [Instr.regular .W64 .W8 (.add (.reg .ah) (.regOrMem (.reg .bh))),
     .regular .W64 .W32 (.add (.reg (.low .rax .W32)) (.imm (.int64 1))),
     .regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.imm (.int64 1))),
     .regular .W64 .W8 (.and (.mem ⟨some (.reg .rsp), none, .int64 8⟩) (.imm (.int64 1))),
     .regular .W64 .W16 (.adc (.reg (.low .rax .W16)) (.imm (.int64 1))),
     .regular .W64 .W8 (.sbb (.reg .ah) (.imm (.int64 1))),
     .regular .W64 .W16 (.mov (.reg (.low .rax .W16)) (.imm (.int64 1)))].all
      (fun i => !narrowRIB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
