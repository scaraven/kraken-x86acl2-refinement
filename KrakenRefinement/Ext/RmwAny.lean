import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.RmwAny.Sound

/-!
# Stage T5 (`RmwAny`): the batch in `S_ext`, and its classifier on a test program

* `rmwAny_le_ext`: `S_rmwAny ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwAny`: `ProgIn S_ext p` from the Boolean classifier `rmwAnyB`;
* `rmwAnyProg`: 156 instructions, every (operation, kind, width) of the batch once: `op [m], r`,
  `op r, [m]`, `op [m], imm` for the seven ALU operations and `adc`/`sbb` at the four widths
  (108), `inc dec neg not [m]` at the four widths (16), group 2 at the four widths (28, with the
  counts `cl`, 1 and 3; the narrow rotates by 1 or 3 only) and `shld`/`shrd` at 32 and 64 bits (4).
  The operands cycle through rip-relative, absolute, index-only with a 64-bit and with a 32-bit
  index, and base + 16-bit index (the S4 kind). `rmwAnyProg_classified` checks it by kernel
  evaluation, `rmwAnyProg_encodes` that each has an encoding, and `rmwAnyB_rejects` that the
  classifier rejects neighbouring forms outside the batch (address size 32, the narrow rotates by
  `cl` or past their bound, `shld` at 16 bits, register forms, `mov`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwAny` is contained in `S_ext`. -/
theorem rmwAny_le_ext : ∀ i, S_rmwAny i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwAny {p : Program} (h : allInstrs rmwAnyB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwAny_le_ext (progIn_of_all (fun _ => rmwAnyB_sound) h)

/-- `[rip + 0x100]`. -/
abbrev mRip : AddrExpr := ⟨some .rip, none, .int64 0x100⟩
/-- `[0x600000]`. -/
abbrev mAbs : AddrExpr := ⟨none, none, .int64 0x600000⟩
/-- `[rcx*8 + 0x10]`. -/
abbrev mIx8 : AddrExpr := ⟨none, some ⟨.rcx, .W64⟩, .int64 0x10⟩
/-- `[r13*4 - 8]`. -/
abbrev mIx4 : AddrExpr := ⟨none, some ⟨.r13, .W32⟩, .int64 (-8)⟩
/-- `[rsi + r8*2 + 4]`. -/
abbrev mBix : AddrExpr := ⟨some (.reg .rsi), some ⟨.r8, .W16⟩, .int64 4⟩

/-- 156 instructions of `S_rmwAny`. -/
def rmwAnyProg : Program :=
  [.instr (.regular .W64 .W8 (.add (.mem mRip) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.add (.reg (.low .rdx .W8)) (.mem mAbs))),
   .instr (.regular .W64 .W8 (.add (.mem mIx8) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.add (.mem mIx4) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.add (.reg (.low .r15 .W16)) (.mem mBix))),
   .instr (.regular .W64 .W16 (.add (.mem mRip) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.add (.mem mAbs) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.add (.reg (.low .rdx .W32)) (.mem mIx8))),
   .instr (.regular .W64 .W32 (.add (.mem mIx4) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.add (.mem mBix) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.add (.reg (.low .r15 .W64)) (.mem mRip))),
   .instr (.regular .W64 .W64 (.add (.mem mAbs) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.or (.mem mIx8) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.or (.reg (.low .rdx .W8)) (.mem mIx4))),
   .instr (.regular .W64 .W8 (.or (.mem mBix) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.or (.mem mRip) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.or (.reg (.low .r15 .W16)) (.mem mAbs))),
   .instr (.regular .W64 .W16 (.or (.mem mIx8) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.or (.mem mIx4) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.or (.reg (.low .rdx .W32)) (.mem mBix))),
   .instr (.regular .W64 .W32 (.or (.mem mRip) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.or (.mem mAbs) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.or (.reg (.low .r15 .W64)) (.mem mIx8))),
   .instr (.regular .W64 .W64 (.or (.mem mIx4) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.and (.mem mBix) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.and (.reg (.low .rdx .W8)) (.mem mRip))),
   .instr (.regular .W64 .W8 (.and (.mem mAbs) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.and (.mem mIx8) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.and (.reg (.low .r15 .W16)) (.mem mIx4))),
   .instr (.regular .W64 .W16 (.and (.mem mBix) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.and (.mem mRip) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.and (.reg (.low .rdx .W32)) (.mem mAbs))),
   .instr (.regular .W64 .W32 (.and (.mem mIx8) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.and (.mem mIx4) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.and (.reg (.low .r15 .W64)) (.mem mBix))),
   .instr (.regular .W64 .W64 (.and (.mem mRip) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.sub (.mem mAbs) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.sub (.reg (.low .rdx .W8)) (.mem mIx8))),
   .instr (.regular .W64 .W8 (.sub (.mem mIx4) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.sub (.mem mBix) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.sub (.reg (.low .r15 .W16)) (.mem mRip))),
   .instr (.regular .W64 .W16 (.sub (.mem mAbs) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.sub (.mem mIx8) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.sub (.reg (.low .rdx .W32)) (.mem mIx4))),
   .instr (.regular .W64 .W32 (.sub (.mem mBix) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.sub (.mem mRip) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.sub (.reg (.low .r15 .W64)) (.mem mAbs))),
   .instr (.regular .W64 .W64 (.sub (.mem mIx8) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.xor (.mem mIx4) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.xor (.reg (.low .rdx .W8)) (.mem mBix))),
   .instr (.regular .W64 .W8 (.xor (.mem mRip) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.xor (.mem mAbs) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.xor (.reg (.low .r15 .W16)) (.mem mIx8))),
   .instr (.regular .W64 .W16 (.xor (.mem mIx4) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.xor (.mem mBix) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.mem mRip))),
   .instr (.regular .W64 .W32 (.xor (.mem mAbs) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.xor (.mem mIx8) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.xor (.reg (.low .r15 .W64)) (.mem mIx4))),
   .instr (.regular .W64 .W64 (.xor (.mem mBix) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.cmp (.mem mRip) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.cmp (.reg (.low .rdx .W8)) (.mem mAbs))),
   .instr (.regular .W64 .W8 (.cmp (.mem mIx8) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.cmp (.mem mIx4) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.cmp (.reg (.low .r15 .W16)) (.mem mBix))),
   .instr (.regular .W64 .W16 (.cmp (.mem mRip) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.cmp (.mem mAbs) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.cmp (.reg (.low .rdx .W32)) (.mem mIx8))),
   .instr (.regular .W64 .W32 (.cmp (.mem mIx4) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.cmp (.mem mBix) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.mem mRip))),
   .instr (.regular .W64 .W64 (.cmp (.mem mAbs) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.test (.mem mIx8) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.test (.reg (.low .rdx .W8)) (.mem mIx4))),
   .instr (.regular .W64 .W8 (.test (.mem mBix) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.test (.mem mRip) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.test (.reg (.low .r15 .W16)) (.mem mAbs))),
   .instr (.regular .W64 .W16 (.test (.mem mIx8) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.test (.mem mIx4) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.test (.reg (.low .rdx .W32)) (.mem mBix))),
   .instr (.regular .W64 .W32 (.test (.mem mRip) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.test (.mem mAbs) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.test (.reg (.low .r15 .W64)) (.mem mIx8))),
   .instr (.regular .W64 .W64 (.test (.mem mIx4) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.adc (.mem mBix) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.adc (.reg (.low .rdx .W8)) (.mem mRip))),
   .instr (.regular .W64 .W8 (.adc (.mem mAbs) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.adc (.mem mIx8) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.adc (.reg (.low .r15 .W16)) (.mem mIx4))),
   .instr (.regular .W64 .W16 (.adc (.mem mBix) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.adc (.mem mRip) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.adc (.reg (.low .rdx .W32)) (.mem mAbs))),
   .instr (.regular .W64 .W32 (.adc (.mem mIx8) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.adc (.mem mIx4) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.adc (.reg (.low .r15 .W64)) (.mem mBix))),
   .instr (.regular .W64 .W64 (.adc (.mem mRip) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.sbb (.mem mAbs) (.reg (.low .rdx .W8)))),
   .instr (.regular .W64 .W8 (.sbb (.reg (.low .rdx .W8)) (.mem mIx8))),
   .instr (.regular .W64 .W8 (.sbb (.mem mIx4) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.sbb (.mem mBix) (.reg (.low .r15 .W16)))),
   .instr (.regular .W64 .W16 (.sbb (.reg (.low .r15 .W16)) (.mem mRip))),
   .instr (.regular .W64 .W16 (.sbb (.mem mAbs) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.sbb (.mem mIx8) (.reg (.low .rdx .W32)))),
   .instr (.regular .W64 .W32 (.sbb (.reg (.low .rdx .W32)) (.mem mIx4))),
   .instr (.regular .W64 .W32 (.sbb (.mem mBix) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.sbb (.mem mRip) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W64 (.sbb (.reg (.low .r15 .W64)) (.mem mAbs))),
   .instr (.regular .W64 .W64 (.sbb (.mem mIx8) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W8 (.inc (.mem mIx4))),
   .instr (.regular .W64 .W16 (.inc (.mem mBix))),
   .instr (.regular .W64 .W32 (.inc (.mem mRip))),
   .instr (.regular .W64 .W64 (.inc (.mem mAbs))),
   .instr (.regular .W64 .W8 (.dec (.mem mIx8))),
   .instr (.regular .W64 .W16 (.dec (.mem mIx4))),
   .instr (.regular .W64 .W32 (.dec (.mem mBix))),
   .instr (.regular .W64 .W64 (.dec (.mem mRip))),
   .instr (.regular .W64 .W8 (.neg (.mem mAbs))),
   .instr (.regular .W64 .W16 (.neg (.mem mIx8))),
   .instr (.regular .W64 .W32 (.neg (.mem mIx4))),
   .instr (.regular .W64 .W64 (.neg (.mem mBix))),
   .instr (.regular .W64 .W8 (.not (.mem mRip))),
   .instr (.regular .W64 .W16 (.not (.mem mAbs))),
   .instr (.regular .W64 .W32 (.not (.mem mIx8))),
   .instr (.regular .W64 .W64 (.not (.mem mIx4))),
   .instr (.regular .W64 .W32 (.rol (.mem mBix) .cl)),
   .instr (.regular .W64 .W64 (.rol (.mem mRip) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W8 (.rol (.mem mAbs) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W16 (.rol (.mem mIx8) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W32 (.ror (.mem mIx4) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W64 (.ror (.mem mBix) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W8 (.ror (.mem mRip) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W16 (.ror (.mem mAbs) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W32 (.rcl (.mem mIx8) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W64 (.rcl (.mem mIx4) .cl)),
   .instr (.regular .W64 .W8 (.rcl (.mem mBix) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W16 (.rcl (.mem mRip) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W32 (.rcr (.mem mAbs) .cl)),
   .instr (.regular .W64 .W64 (.rcr (.mem mIx8) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W8 (.rcr (.mem mIx4) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W16 (.rcr (.mem mBix) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W32 (.shl (.mem mRip) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W64 (.shl (.mem mAbs) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W8 (.shl (.mem mIx8) .cl)),
   .instr (.regular .W64 .W16 (.shl (.mem mIx4) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W32 (.shr (.mem mBix) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W64 (.shr (.mem mRip) .cl)),
   .instr (.regular .W64 .W8 (.shr (.mem mAbs) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W16 (.shr (.mem mIx8) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W32 (.sar (.mem mIx4) .cl)),
   .instr (.regular .W64 .W64 (.sar (.mem mBix) (.imm8 (.int64 1)))),
   .instr (.regular .W64 .W8 (.sar (.mem mRip) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W16 (.sar (.mem mAbs) .cl)),
   .instr (.regular .W64 .W32 (.shld (.mem mIx8) (.low .rbx .W32) .cl)),
   .instr (.regular .W64 .W64 (.shld (.mem mIx4) (.low .r15 .W64) (.imm8 (.int64 3)))),
   .instr (.regular .W64 .W32 (.shrd (.mem mBix) (.low .rdi .W32) .cl)),
   .instr (.regular .W64 .W64 (.shrd (.mem mRip) (.low .rax .W64) (.imm8 (.int64 3))))]

/-- The classifier accepts every instruction of `rmwAnyProg`. -/
theorem rmwAnyProg_classified : allInstrs rmwAnyB rmwAnyProg = true := by decide +kernel

theorem rmwAnyProg_progIn : ProgIn S_ext rmwAnyProg :=
  progIn_ext_of_rmwAny rmwAnyProg_classified

/-- Every instruction of `rmwAnyProg` has an encoding (none needs a label), so no form of the
batch is in `S_ext` only vacuously through `Encodable`. -/
theorem rmwAnyProg_encodes :
    (rmwAnyProg.all fun d => match d with
      | .instr i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isSome
      | _ => true) = true := by
  decide +kernel

/-- The classifier rejects neighbouring forms outside the batch. -/
theorem rmwAnyB_rejects :
    [Instr.regular .W32 .W32 (.add (.mem mBix) (.reg (.low .rax .W32))),
     .regular .W32 .W64 (.neg (.mem ⟨none, none, .int64 0x600000⟩)),
     .regular .W64 .W8 (.rol (.mem mRip) .cl),
     .regular .W64 .W16 (.rcr (.mem mAbs) .cl),
     .regular .W64 .W8 (.rcl (.mem mIx8) (.imm8 (.int64 10))),
     .regular .W64 .W16 (.ror (.mem mRip) (.imm8 (.int64 17))),
     .regular .W64 .W16 (.shld (.mem mRip) (.low .rax .W16) .cl),
     .regular .W64 .W32 (.add (.reg (.low .rbx .W32)) (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.mov (.mem mRip) (.reg (.low .rax .W32)))].all
      (fun i => !rmwAnyB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
