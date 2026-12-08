import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.ExtMisc.Sound

/-!
# Stage E4 (`ExtMisc`): the batch in `S_ext`, and its classifier on a test program

* `extMisc_le_ext`: `S_extMisc ⊆ S_ext`, by `ext_embed` (independent of where the batch's
  disjunct sits in `S_A`);
* `progIn_ext_of_extMisc`: `ProgIn S_ext p` from the Boolean classifier `extMiscB`;
* `extMiscProg`: one instruction of each of the 16 forms (the register `movsx` forms with and
  without REX, memory operands with and without an index, `rsp` as base); `extMiscProg_classified`
  checks it by kernel evaluation and `extMiscB_rejects` checks that the classifier rejects
  neighbouring forms outside the batch (`ah` sources, a 16-bit `movsx` destination, address
  size 32, `jmp`/`call` through `[rip + e]`, `jmp r64` at operand size 32, `bswap r16`, `bt`, and
  `bts` at r64/r32 with register and immediate offsets, excluded for finding I-8).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.ExtMisc
open KrakenRefinement.Sim.ExtMisc.Classify

/-- The batch `S_extMisc` is contained in `S_ext`. -/
theorem extMisc_le_ext : ∀ i, S_extMisc i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_extMisc {p : Program} (h : allInstrs extMiscB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono extMisc_le_ext (progIn_of_all (fun _ => extMiscB_sound) h)

/-- One instruction of each `S_extMisc` form. -/
def extMiscProg : Program :=
  [.instr (.regular .W64 .W32 (.movsx (.reg (.low .rax .W32))
     (.reg (.low .rcx .W8) : RegOrMem .W8))),
   .instr (.regular .W64 .W32 (.movsx (.reg (.low .rcx .W32))
     (.reg (.low .rdx .W16) : RegOrMem .W16))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .rax .W64))
     (.reg (.low .r9 .W8) : RegOrMem .W8))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .r10 .W64))
     (.reg (.low .rbx .W16) : RegOrMem .W16))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .rax .W64))
     (.reg (.low .rcx .W32) : RegOrMem .W32))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .rdx .W64))
     (.mem ⟨some (.reg .rsi), none, .int64 8⟩ : RegOrMem .W8))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .rdx .W64))
     (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W16⟩, .int64 4⟩ : RegOrMem .W16))),
   .instr (.regular .W64 .W64 (.movsx (.reg (.low .r8 .W64))
     (.mem ⟨some (.reg .rsp), none, .int64 16⟩ : RegOrMem .W32))),
   .instr (.regular .W64 .W64 .cld),
   .instr (.regular .W64 .W64 .std),
   .instr (.regular .W64 .W64 (.nop 3)),
   .instr (.regular .W64 .W64
     (.jmp (.mem ⟨some (.reg .rdi), some ⟨.rbx, .W64⟩, .int64 0⟩))),
   .instr (.regular .W64 .W64 (.call (.mem ⟨some (.reg .rax), none, .int64 8⟩))),
   .instr (.regular .W64 .W64 (.jmp (.reg (.low .rax .W64)))),
   .instr (.regular .W64 .W64 (.bswap (.low .rax .W64))),
   .instr (.regular .W64 .W32 (.bswap (.low .rcx .W32)))]

/-- The classifier accepts every instruction of `extMiscProg` (and none is `pop rsp`). -/
theorem extMiscProg_classified : allInstrs extMiscB extMiscProg = true := by decide +kernel

theorem extMiscProg_progIn : ProgIn S_ext extMiscProg :=
  progIn_ext_of_extMisc extMiscProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem extMiscB_rejects :
    [Instr.regular .W64 .W32 (.movsx (.reg (.low .rax .W32)) (.reg .ah : RegOrMem .W8)),
     .regular .W64 .W16 (.movsx (.reg (.low .rax .W16)) (.reg (.low .rcx .W8) : RegOrMem .W8)),
     .regular .W64 .W32 (.movsx (.reg (.low .rax .W32))
       (.mem ⟨some (.reg .rsi), none, .int64 0⟩ : RegOrMem .W8)),
     .regular .W32 .W64 (.movsx (.reg (.low .rax .W64))
       (.mem ⟨some (.reg .rsi), none, .int64 0⟩ : RegOrMem .W8)),
     .regular .W64 .W64 (.jmp (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W64 .W64 (.call (.mem ⟨some .rip, none, .int64 0⟩)),
     .regular .W64 .W32 (.jmp (.reg (.low .rax .W64))),
     .regular .W64 .W16 (.bswap (.low .rax .W16)),
     .regular .W64 .W64 (.bt (.low .rax .W64) (.imm (.int64 3))),
     .regular .W64 .W64 (.bts (.low .rax .W64) (.imm (.int64 3))),
     .regular .W64 .W64 (.bts (.low .rax .W64) (.reg (.low .rcx .W64))),
     .regular .W64 .W32 (.bts (.low .rax .W32) (.imm (.int64 3))),
     .regular .W64 .W32 (.bts (.low .rax .W32) (.reg (.low .rcx .W32)))].all
      (fun i => !extMiscB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
