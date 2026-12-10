import KrakenRefinement.Ext.RmwAny32
import KrakenRefinement.Sim.Forms.BitCount32.Sound

/-!
# Stage T5 pass 3 (`BitCount32`): the address-size-32 bit counts in `S_ext`, and their classifier
on a test program

* `bitCountAny32_le_ext`: `S_bitCountAny32 ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_bitCountAny32`: `ProgIn S_ext p` from the Boolean classifier `bitCountAny32B`;
* `bitCountAny32Prog`: 24 instructions, each of the 12 cells twice, the operands cycling through
  base only (`[rbx - 0x10]`), absolute, index-only with a 64-bit and a 32-bit index register, and
  base + index. `bitCountAny32Prog_classified` checks it by kernel evaluation,
  `bitCountAny32Prog_encodes` that each has an encoding, and `bitCountAny32B_rejects` that the
  classifier rejects neighbouring forms outside the batch (a `rip` base at address size 32,
  which has no encoding (`bitCountAny32_rip_unencodable`), the 8-bit forms, address size 64,
  register sources).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.BitCount32
open KrakenRefinement.Sim.BitCount32.Classify

/-- The batch `S_bitCountAny32` is contained in `S_ext`. -/
theorem bitCountAny32_le_ext : ∀ i, S_bitCountAny32 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_bitCountAny32 {p : Program} (h : allInstrs bitCountAny32B p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono bitCountAny32_le_ext (progIn_of_all (fun _ => bitCountAny32B_sound) h)

/-- 24 instructions of `S_bitCountAny32`, every cell of the batch twice. -/
def bitCountAny32Prog : Program :=
  [.instr (.regular .W32 .W64 (.tzcnt (.low .rax .W64) (.mem mB32))),
   .instr (.regular .W32 .W64 (.tzcnt (.low .rax .W64) (.mem mAbs))),
   .instr (.regular .W32 .W64 (.lzcnt (.low .r9 .W64) (.mem mIx8))),
   .instr (.regular .W32 .W64 (.lzcnt (.low .r9 .W64) (.mem mIx4))),
   .instr (.regular .W32 .W64 (.popcnt (.low .rbx .W64) (.mem mBix))),
   .instr (.regular .W32 .W64 (.popcnt (.low .rbx .W64) (.mem mB32))),
   .instr (.regular .W32 .W64 (.bsr (.low .r12 .W64) (.mem mAbs))),
   .instr (.regular .W32 .W64 (.bsr (.low .r12 .W64) (.mem mIx8))),
   .instr (.regular .W32 .W32 (.tzcnt (.low .rdx .W32) (.mem mIx4))),
   .instr (.regular .W32 .W32 (.tzcnt (.low .rdx .W32) (.mem mBix))),
   .instr (.regular .W32 .W32 (.lzcnt (.low .r10 .W32) (.mem mB32))),
   .instr (.regular .W32 .W32 (.lzcnt (.low .r10 .W32) (.mem mAbs))),
   .instr (.regular .W32 .W32 (.popcnt (.low .rcx .W32) (.mem mIx8))),
   .instr (.regular .W32 .W32 (.popcnt (.low .rcx .W32) (.mem mIx4))),
   .instr (.regular .W32 .W32 (.bsr (.low .rdi .W32) (.mem mBix))),
   .instr (.regular .W32 .W32 (.bsr (.low .rdi .W32) (.mem mB32))),
   .instr (.regular .W32 .W16 (.tzcnt (.low .rsi .W16) (.mem mAbs))),
   .instr (.regular .W32 .W16 (.tzcnt (.low .rsi .W16) (.mem mIx8))),
   .instr (.regular .W32 .W16 (.lzcnt (.low .r15 .W16) (.mem mIx4))),
   .instr (.regular .W32 .W16 (.lzcnt (.low .r15 .W16) (.mem mBix))),
   .instr (.regular .W32 .W16 (.popcnt (.low .rbp .W16) (.mem mB32))),
   .instr (.regular .W32 .W16 (.popcnt (.low .rbp .W16) (.mem mAbs))),
   .instr (.regular .W32 .W16 (.bsr (.low .r8 .W16) (.mem mIx8))),
   .instr (.regular .W32 .W16 (.bsr (.low .r8 .W16) (.mem mIx4)))]

/-- The classifier accepts every instruction of `bitCountAny32Prog`. -/
theorem bitCountAny32Prog_classified : allInstrs bitCountAny32B bitCountAny32Prog = true := by
  decide +kernel

theorem bitCountAny32Prog_progIn : ProgIn S_ext bitCountAny32Prog :=
  progIn_ext_of_bitCountAny32 bitCountAny32Prog_classified

/-- Every instruction of `bitCountAny32Prog` has an encoding (none needs a label), so no form of
the batch is in `S_ext` only vacuously through `Encodable`. -/
theorem bitCountAny32Prog_encodes :
    (bitCountAny32Prog.all fun d => match d with
      | .instr i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isSome
      | _ => true) = true := by
  decide +kernel

/-- The classifier rejects neighbouring forms outside the batch. -/
theorem bitCountAny32B_rejects :
    [Instr.regular .W32 .W64 (.tzcnt (.low .rax .W64) (.mem mRip)),
     .regular .W32 .W16 (.bsr (.low .rax .W16) (.mem mRip)),
     .regular .W32 .W8 (.popcnt (.low .rax .W8) (.mem mB32)),
     .regular .W64 .W32 (.lzcnt (.low .rax .W32) (.mem mB32)),
     .regular .W16 .W32 (.lzcnt (.low .rax .W32) (.mem mB32)),
     .regular .W32 .W64 (.tzcnt (.low .rax .W64) (.reg (.low .rcx .W64))),
     .regular .W32 .W32 (.add (.mem mB32) (.reg (.low .rax .W32)))].all
      (fun i => !bitCountAny32B i) = true := by
  decide +kernel

/-- A `rip` base at address size 32 has no encoding (so the batch's no-rip conjunct loses no
encodable instruction). -/
theorem bitCountAny32_rip_unencodable :
    [Instr.regular .W32 .W64 (.tzcnt (.low .rax .W64) (.mem mRip)),
     .regular .W32 .W32 (.lzcnt (.low .rax .W32) (.mem mRip)),
     .regular .W32 .W16 (.popcnt (.low .rax .W16) (.mem mRip)),
     .regular .W32 .W64 (.bsr (.low .rax .W64) (.mem mRip))].all
      (fun i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isNone) = true := by
  decide +kernel

end KrakenRefinement.Ext
