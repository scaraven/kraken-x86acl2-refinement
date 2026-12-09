import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Bts.Sound16

/-!
# Stage S3 (`Bts`): the 16-bit batch in `S_ext`, and its classifier on a test program

* `bts16_le_ext`: `S_bts16 ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_bts16`: `ProgIn S_ext p` from the Boolean classifier `bts16B`;
* `bts16Prog`: 5 instructions, every form at least once, with and without a REX prefix, registers
  among `r8`-`r15`, and immediates below and above the width; `bts16Prog_classified` checks it by
  kernel evaluation, and `bts16B_rejects` checks that the classifier rejects the neighbouring forms
  outside the batch (widths 32 and 8, a memory destination, a memory source, `bt`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Bts
open KrakenRefinement.Sim.Bts.Classify

/-- The batch `S_bts16` is contained in `S_ext`. -/
theorem bts16_le_ext : ∀ i, S_bts16 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_bts16 {p : Program} (h : allInstrs bts16B p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono bts16_le_ext (progIn_of_all (fun _ => bts16B_sound) h)

/-- 5 instructions of `S_bts16`, every form at least once. -/
def bts16Prog : Program :=
  [.instr (.regular .W64 .W16 (.bts (.low .rax .W16) (.reg (.low .rcx .W16)))),
   .instr (.regular .W64 .W16 (.bts (.low .r9 .W16) (.reg (.low .r10 .W16)))),
   .instr (.regular .W64 .W16 (.bts (.low .rdx .W16) (.imm (.int64 15)))),
   .instr (.regular .W64 .W16 (.btc (.reg (.low .rbx .W16)) (.regOrMem (.reg (.low .rdx .W16))))),
   .instr (.regular .W64 .W16 (.btc (.reg (.low .r11 .W16)) (.imm (.int64 19))))]

/-- The classifier accepts every instruction of `bts16Prog` (and none is `pop rsp`). -/
theorem bts16Prog_classified : allInstrs bts16B bts16Prog = true := by decide +kernel

theorem bts16Prog_progIn : ProgIn S_ext bts16Prog := progIn_ext_of_bts16 bts16Prog_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem bts16B_rejects :
    [Instr.regular .W64 .W32 (.bts (.low .rax .W32) (.reg (.low .rcx .W32))),
     .regular .W64 .W8 (.bts (.low .rax .W8) (.imm (.int64 3))),
     .regular .W64 .W8 (.btc (.reg (.low .rax .W8)) (.imm (.int64 3))),
     .regular .W64 .W16 (.btc (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.regOrMem (.reg (.low .rcx .W16)))),
     .regular .W64 .W16 (.btc (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.imm (.int64 3))),
     .regular .W64 .W16 (.btc (.reg (.low .rax .W16)) (.regOrMem (.mem ⟨some (.reg .rdi), none,
       .int64 0⟩))),
     .regular .W64 .W16 (.bt (.low .rax .W16) (.reg (.low .rcx .W16)))].all
      (fun i => !bts16B i) = true := by
  decide +kernel

end KrakenRefinement.Ext
