import KrakenRefinement.Ext.RmwAny
import KrakenRefinement.Sim.Forms.RmwAny32.Sound

/-!
# Stage T5 pass 2 (`RmwAny32`): the address-size-32 batch in `S_ext`, and its classifier on a
test program

* `rmwAny32_le_ext`: `S_rmwAny32 ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwAny32`: `ProgIn S_ext p` from the Boolean classifier `rmwAny32B`;
* `rmwAny32Prog`: `rmwAnyProg` (`Ext/RmwAny.lean`) at address size 32, with the rip-relative
  operand replaced by a base register (`[rbx - 0x10]`): 180 instructions, every one of the 176
  cells, the operands cycling through base only, absolute, index-only with a 64-bit and a 32-bit
  index register, and base + index. `rmwAny32Prog_classified` checks it by kernel evaluation,
  `rmwAny32Prog_encodes` that each has an encoding, and `rmwAny32B_rejects` that the classifier
  rejects neighbouring forms outside the batch (a `rip` base at address size 32, which has no
  encoding, address size 64, the narrow rotates by `cl` or past their bound, `shld` at 16 bits,
  register forms, `mov`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwAny32` is contained in `S_ext`. -/
theorem rmwAny32_le_ext : ∀ i, S_rmwAny32 i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwAny32 {p : Program} (h : allInstrs rmwAny32B p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwAny32_le_ext (progIn_of_all (fun _ => rmwAny32B_sound) h)

/-- `[rbx - 0x10]`. -/
abbrev mB32 : AddrExpr := ⟨some (.reg .rbx), none, .int64 (-0x10)⟩

/-- 180 instructions of `S_rmwAny32`, every cell of the batch at least once. -/
def rmwAny32Prog : Program :=
  [.instr (.regular .W32 .W8 (.add (.mem mB32) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.add (.reg (.low .rdx .W8)) (.mem mAbs))),
   .instr (.regular .W32 .W8 (.add (.mem mIx8) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.add (.mem mIx4) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.add (.reg (.low .r15 .W16)) (.mem mBix))),
   .instr (.regular .W32 .W16 (.add (.mem mB32) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.add (.mem mAbs) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.add (.reg (.low .rdx .W32)) (.mem mIx8))),
   .instr (.regular .W32 .W32 (.add (.mem mIx4) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.add (.mem mBix) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.add (.reg (.low .r15 .W64)) (.mem mB32))),
   .instr (.regular .W32 .W64 (.add (.mem mAbs) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.or (.mem mIx8) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.or (.reg (.low .rdx .W8)) (.mem mIx4))),
   .instr (.regular .W32 .W8 (.or (.mem mBix) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.or (.mem mB32) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.or (.reg (.low .r15 .W16)) (.mem mAbs))),
   .instr (.regular .W32 .W16 (.or (.mem mIx8) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.or (.mem mIx4) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.or (.reg (.low .rdx .W32)) (.mem mBix))),
   .instr (.regular .W32 .W32 (.or (.mem mB32) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.or (.mem mAbs) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.or (.reg (.low .r15 .W64)) (.mem mIx8))),
   .instr (.regular .W32 .W64 (.or (.mem mIx4) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.and (.mem mBix) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.and (.reg (.low .rdx .W8)) (.mem mB32))),
   .instr (.regular .W32 .W8 (.and (.mem mAbs) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.and (.mem mIx8) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.and (.reg (.low .r15 .W16)) (.mem mIx4))),
   .instr (.regular .W32 .W16 (.and (.mem mBix) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.and (.mem mB32) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.and (.reg (.low .rdx .W32)) (.mem mAbs))),
   .instr (.regular .W32 .W32 (.and (.mem mIx8) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.and (.mem mIx4) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.and (.reg (.low .r15 .W64)) (.mem mBix))),
   .instr (.regular .W32 .W64 (.and (.mem mB32) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.sub (.mem mAbs) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.sub (.reg (.low .rdx .W8)) (.mem mIx8))),
   .instr (.regular .W32 .W8 (.sub (.mem mIx4) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.sub (.mem mBix) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.sub (.reg (.low .r15 .W16)) (.mem mB32))),
   .instr (.regular .W32 .W16 (.sub (.mem mAbs) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.sub (.mem mIx8) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.sub (.reg (.low .rdx .W32)) (.mem mIx4))),
   .instr (.regular .W32 .W32 (.sub (.mem mBix) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.sub (.mem mB32) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.sub (.reg (.low .r15 .W64)) (.mem mAbs))),
   .instr (.regular .W32 .W64 (.sub (.mem mIx8) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.xor (.mem mIx4) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.xor (.reg (.low .rdx .W8)) (.mem mBix))),
   .instr (.regular .W32 .W8 (.xor (.mem mB32) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.xor (.mem mAbs) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.xor (.reg (.low .r15 .W16)) (.mem mIx8))),
   .instr (.regular .W32 .W16 (.xor (.mem mIx4) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.xor (.mem mBix) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.xor (.reg (.low .rdx .W32)) (.mem mB32))),
   .instr (.regular .W32 .W32 (.xor (.mem mAbs) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.xor (.mem mIx8) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.xor (.reg (.low .r15 .W64)) (.mem mIx4))),
   .instr (.regular .W32 .W64 (.xor (.mem mBix) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.cmp (.mem mB32) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.cmp (.reg (.low .rdx .W8)) (.mem mAbs))),
   .instr (.regular .W32 .W8 (.cmp (.mem mIx8) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.cmp (.mem mIx4) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.cmp (.reg (.low .r15 .W16)) (.mem mBix))),
   .instr (.regular .W32 .W16 (.cmp (.mem mB32) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.cmp (.mem mAbs) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.cmp (.reg (.low .rdx .W32)) (.mem mIx8))),
   .instr (.regular .W32 .W32 (.cmp (.mem mIx4) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.cmp (.mem mBix) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.cmp (.reg (.low .r15 .W64)) (.mem mB32))),
   .instr (.regular .W32 .W64 (.cmp (.mem mAbs) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.test (.mem mIx8) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.test (.reg (.low .rdx .W8)) (.mem mIx4))),
   .instr (.regular .W32 .W8 (.test (.mem mBix) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.test (.mem mB32) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.test (.reg (.low .r15 .W16)) (.mem mAbs))),
   .instr (.regular .W32 .W16 (.test (.mem mIx8) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.test (.mem mIx4) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.test (.reg (.low .rdx .W32)) (.mem mBix))),
   .instr (.regular .W32 .W32 (.test (.mem mB32) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.test (.mem mAbs) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.test (.reg (.low .r15 .W64)) (.mem mIx8))),
   .instr (.regular .W32 .W64 (.test (.mem mIx4) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.adc (.mem mBix) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.adc (.reg (.low .rdx .W8)) (.mem mB32))),
   .instr (.regular .W32 .W8 (.adc (.mem mAbs) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.adc (.mem mIx8) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.adc (.reg (.low .r15 .W16)) (.mem mIx4))),
   .instr (.regular .W32 .W16 (.adc (.mem mBix) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.adc (.mem mB32) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.adc (.reg (.low .rdx .W32)) (.mem mAbs))),
   .instr (.regular .W32 .W32 (.adc (.mem mIx8) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.adc (.mem mIx4) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.adc (.reg (.low .r15 .W64)) (.mem mBix))),
   .instr (.regular .W32 .W64 (.adc (.mem mB32) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.sbb (.mem mAbs) (.reg (.low .rdx .W8)))),
   .instr (.regular .W32 .W8 (.sbb (.reg (.low .rdx .W8)) (.mem mIx8))),
   .instr (.regular .W32 .W8 (.sbb (.mem mIx4) (.imm (.int64 5)))),
   .instr (.regular .W32 .W16 (.sbb (.mem mBix) (.reg (.low .r15 .W16)))),
   .instr (.regular .W32 .W16 (.sbb (.reg (.low .r15 .W16)) (.mem mB32))),
   .instr (.regular .W32 .W16 (.sbb (.mem mAbs) (.imm (.int64 0x1234)))),
   .instr (.regular .W32 .W32 (.sbb (.mem mIx8) (.reg (.low .rdx .W32)))),
   .instr (.regular .W32 .W32 (.sbb (.reg (.low .rdx .W32)) (.mem mIx4))),
   .instr (.regular .W32 .W32 (.sbb (.mem mBix) (.imm (.int64 (-2))))),
   .instr (.regular .W32 .W64 (.sbb (.mem mB32) (.reg (.low .r15 .W64)))),
   .instr (.regular .W32 .W64 (.sbb (.reg (.low .r15 .W64)) (.mem mAbs))),
   .instr (.regular .W32 .W64 (.sbb (.mem mIx8) (.imm (.int64 0x12345678)))),
   .instr (.regular .W32 .W8 (.inc (.mem mIx4))),
   .instr (.regular .W32 .W16 (.inc (.mem mBix))),
   .instr (.regular .W32 .W32 (.inc (.mem mB32))),
   .instr (.regular .W32 .W64 (.inc (.mem mAbs))),
   .instr (.regular .W32 .W8 (.dec (.mem mIx8))),
   .instr (.regular .W32 .W16 (.dec (.mem mIx4))),
   .instr (.regular .W32 .W32 (.dec (.mem mBix))),
   .instr (.regular .W32 .W64 (.dec (.mem mB32))),
   .instr (.regular .W32 .W8 (.neg (.mem mAbs))),
   .instr (.regular .W32 .W16 (.neg (.mem mIx8))),
   .instr (.regular .W32 .W32 (.neg (.mem mIx4))),
   .instr (.regular .W32 .W64 (.neg (.mem mBix))),
   .instr (.regular .W32 .W8 (.not (.mem mB32))),
   .instr (.regular .W32 .W16 (.not (.mem mAbs))),
   .instr (.regular .W32 .W32 (.not (.mem mIx8))),
   .instr (.regular .W32 .W64 (.not (.mem mIx4))),
   .instr (.regular .W32 .W32 (.rol (.mem mBix) .cl)),
   .instr (.regular .W32 .W32 (.rol (.mem mB32) (.imm8 (.int64 1)))),
   .instr (.regular .W32 .W64 (.rol (.mem mAbs) .cl)),
   .instr (.regular .W32 .W64 (.rol (.mem mIx8) (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W8 (.rol (.mem mIx4) (.imm8 (.int64 5)))),
   .instr (.regular .W32 .W16 (.rol (.mem mBix) (.imm8 (.int64 1)))),
   .instr (.regular .W32 .W32 (.ror (.mem mB32) .cl)),
   .instr (.regular .W32 .W32 (.ror (.mem mAbs) (.imm8 (.int64 2)))),
   .instr (.regular .W32 .W64 (.ror (.mem mIx8) .cl)),
   .instr (.regular .W32 .W64 (.ror (.mem mIx4) (.imm8 (.int64 4)))),
   .instr (.regular .W32 .W8 (.ror (.mem mBix) (.imm8 (.int64 1)))),
   .instr (.regular .W32 .W16 (.ror (.mem mB32) (.imm8 (.int64 2)))),
   .instr (.regular .W32 .W32 (.rcl (.mem mAbs) .cl)),
   .instr (.regular .W32 .W32 (.rcl (.mem mIx8) (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W64 (.rcl (.mem mIx4) .cl)),
   .instr (.regular .W32 .W64 (.rcl (.mem mBix) (.imm8 (.int64 5)))),
   .instr (.regular .W32 .W8 (.rcl (.mem mB32) (.imm8 (.int64 2)))),
   .instr (.regular .W32 .W16 (.rcl (.mem mAbs) (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W32 (.rcr (.mem mIx8) .cl)),
   .instr (.regular .W32 .W32 (.rcr (.mem mIx4) (.imm8 (.int64 4)))),
   .instr (.regular .W32 .W64 (.rcr (.mem mBix) .cl)),
   .instr (.regular .W32 .W64 (.rcr (.mem mB32) (.imm8 (.int64 1)))),
   .instr (.regular .W32 .W8 (.rcr (.mem mAbs) (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W16 (.rcr (.mem mIx8) (.imm8 (.int64 4)))),
   .instr (.regular .W32 .W32 (.shl (.mem mIx4) .cl)),
   .instr (.regular .W32 .W32 (.shl (.mem mBix) (.imm8 (.int64 5)))),
   .instr (.regular .W32 .W64 (.shl (.mem mB32) .cl)),
   .instr (.regular .W32 .W64 (.shl (.mem mAbs) (.imm8 (.int64 2)))),
   .instr (.regular .W32 .W8 (.shl (.mem mIx8) .cl)),
   .instr (.regular .W32 .W8 (.shl (.mem mIx4) (.imm8 (.int64 4)))),
   .instr (.regular .W32 .W16 (.shl (.mem mBix) .cl)),
   .instr (.regular .W32 .W16 (.shl (.mem mB32) (.imm8 (.int64 1)))),
   .instr (.regular .W32 .W32 (.shr (.mem mAbs) .cl)),
   .instr (.regular .W32 .W32 (.shr (.mem mIx8) (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W64 (.shr (.mem mIx4) .cl)),
   .instr (.regular .W32 .W64 (.shr (.mem mBix) (.imm8 (.int64 5)))),
   .instr (.regular .W32 .W8 (.shr (.mem mB32) .cl)),
   .instr (.regular .W32 .W8 (.shr (.mem mAbs) (.imm8 (.int64 2)))),
   .instr (.regular .W32 .W16 (.shr (.mem mIx8) .cl)),
   .instr (.regular .W32 .W16 (.shr (.mem mIx4) (.imm8 (.int64 4)))),
   .instr (.regular .W32 .W32 (.sar (.mem mBix) .cl)),
   .instr (.regular .W32 .W32 (.sar (.mem mB32) (.imm8 (.int64 1)))),
   .instr (.regular .W32 .W64 (.sar (.mem mAbs) .cl)),
   .instr (.regular .W32 .W64 (.sar (.mem mIx8) (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W8 (.sar (.mem mIx4) .cl)),
   .instr (.regular .W32 .W8 (.sar (.mem mBix) (.imm8 (.int64 5)))),
   .instr (.regular .W32 .W16 (.sar (.mem mB32) .cl)),
   .instr (.regular .W32 .W16 (.sar (.mem mAbs) (.imm8 (.int64 2)))),
   .instr (.regular .W32 .W32 (.shld (.mem mIx8) (.low .rdi .W32) .cl)),
   .instr (.regular .W32 .W32 (.shld (.mem mIx4) (.low .rax .W32) (.imm8 (.int64 4)))),
   .instr (.regular .W32 .W64 (.shld (.mem mBix) (.low .rdx .W64) .cl)),
   .instr (.regular .W32 .W64 (.shld (.mem mB32) (.low .r9 .W64) (.imm8 (.int64 1)))),
   .instr (.regular .W32 .W32 (.shrd (.mem mAbs) (.low .rbx .W32) .cl)),
   .instr (.regular .W32 .W32 (.shrd (.mem mIx8) (.low .r15 .W32) (.imm8 (.int64 3)))),
   .instr (.regular .W32 .W64 (.shrd (.mem mIx4) (.low .rdi .W64) .cl)),
   .instr (.regular .W32 .W64 (.shrd (.mem mBix) (.low .rax .W64) (.imm8 (.int64 5))))]

/-- The classifier accepts every instruction of `rmwAny32Prog`. -/
theorem rmwAny32Prog_classified : allInstrs rmwAny32B rmwAny32Prog = true := by decide +kernel

theorem rmwAny32Prog_progIn : ProgIn S_ext rmwAny32Prog :=
  progIn_ext_of_rmwAny32 rmwAny32Prog_classified

/-- Every instruction of `rmwAny32Prog` has an encoding (none needs a label), so no form of the
batch is in `S_ext` only vacuously through `Encodable`. -/
theorem rmwAny32Prog_encodes :
    (rmwAny32Prog.all fun d => match d with
      | .instr i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isSome
      | _ => true) = true := by
  decide +kernel

/-- The classifier rejects neighbouring forms outside the batch. -/
theorem rmwAny32B_rejects :
    [Instr.regular .W32 .W32 (.add (.mem mRip) (.reg (.low .rax .W32))),
     .regular .W32 .W64 (.neg (.mem mRip)),
     .regular .W64 .W32 (.add (.mem mBix) (.reg (.low .rax .W32))),
     .regular .W32 .W8 (.rol (.mem mB32) .cl),
     .regular .W32 .W16 (.rcr (.mem mAbs) .cl),
     .regular .W32 .W8 (.rcl (.mem mIx8) (.imm8 (.int64 10))),
     .regular .W32 .W16 (.ror (.mem mB32) (.imm8 (.int64 17))),
     .regular .W32 .W16 (.shld (.mem mB32) (.low .rax .W16) .cl),
     .regular .W32 .W32 (.add (.reg (.low .rbx .W32)) (.reg (.low .rax .W32))),
     .regular .W32 .W32 (.mov (.mem mB32) (.reg (.low .rax .W32)))].all
      (fun i => !rmwAny32B i) = true := by
  decide +kernel

/-- A `rip` base at address size 32 has no encoding (so the batch's no-rip conjunct loses no
encodable instruction). -/
theorem rmwAny32_rip_unencodable :
    (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {}
      (.regular .W32 .W32 (.add (.mem mRip) (.reg (.low .rax .W32))))).isSome = false := by
  decide +kernel

end KrakenRefinement.Ext
