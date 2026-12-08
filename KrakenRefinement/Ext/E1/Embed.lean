import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.AluCarry.Sound
import KrakenRefinement.Sim.Forms.Reg32.Sound
import KrakenRefinement.Programs.Layout

/-!
# Stage E1: the batches `S_aluCarry` and `S_reg32` in `S_ext`, and the E1 test program

* `aluCarry_le_ext`, `reg32_le_ext`: the embeddings (by `ext_embed`, independent of where the
  two disjuncts sit in `S_A`).
* `e1Image`: one instruction of every E1 form (both memory shapes of `adc`/`sbb r64, m64`, the
  accumulator encodings `REX.W 1D id`, `1D id`, `REX.W A9 id`, `A9 id`, and both spellings of
  `imul` with an immediate), at `0x401000`, with the bytes `Enc.enc` gives them under the
  default hint (checked against GNU as, `test/genc/e1/`).
* `e1_progIn`: every instruction of it is in `S_ext` (EXTEND-ABC §2.3 (1)), by the classifiers
  `aluCarryB`, `reg32B` and `decide +kernel`; `e1_encodable`: the encoder accepts every form at
  its address and size (§2.3 (2)).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Programs

theorem aluCarry_le_ext : ∀ i, AluCarry.S_aluCarry i → S_ext i := by ext_embed

theorem reg32_le_ext : ∀ i, Reg32.S_reg32 i → S_ext i := by ext_embed

/-- The E1 forms, one instruction each (address size 64). -/
def e1Instrs : List Instr := [
  .regular .W64 .W64 (.adc (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64)))),
  .regular .W64 .W32 (.sub (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rbx .W32)))),
  .regular .W64 .W64 (.sbb (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r9 .W64)))),
  .regular .W64 .W32 (.adc (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .r10 .W32)))),
  .regular .W64 .W32 (.sbb (.reg (.low .r11 .W32)) (.regOrMem (.reg (.low .rsi .W32)))),
  .regular .W64 .W64 (.adc (.reg (.low .rdi .W64)) (.imm (.int64 5))),
  .regular .W64 .W64 (.sbb (.reg (.low .rax .W64)) (.imm (.int64 1000))),
  .regular .W64 .W32 (.adc (.reg (.low .r8 .W32)) (.imm (.int64 (-3)))),
  .regular .W64 .W32 (.sbb (.reg (.low .rax .W32)) (.imm (.int64 70000))),
  .regular .W64 .W64 (.adc (.reg (.low .rax .W64))
    (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩))),
  .regular .W64 .W64 (.sbb (.reg (.low .r12 .W64))
    (.regOrMem (.mem ⟨some (.reg .rbp), some ⟨.rcx, .W64⟩, .int64 0⟩))),
  .regular .W64 .W32 (.and (.reg (.low .rbx .W32)) (.regOrMem (.reg (.low .r13 .W32)))),
  .regular .W64 .W32 (.cmp (.reg (.low .r14 .W32)) (.regOrMem (.reg (.low .rcx .W32)))),
  .regular .W64 .W64 (.or (.reg (.low .r15 .W64)) (.imm (.int64 0x40))),
  .regular .W64 .W64 (.xor (.reg (.low .rax .W64)) (.imm (.int64 (-1)))),
  .regular .W64 .W32 (.add (.reg (.low .rsi .W32)) (.imm (.int64 300))),
  .regular .W64 .W32 (.sub (.reg (.low .rax .W32)) (.imm (.int64 7))),
  .regular .W64 .W32 (.and (.reg (.low .rdi .W32)) (.imm (.int64 0xff))),
  .regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.imm (.int64 0x12345))),
  .regular .W64 .W64 (.test (.reg (.low .rax .W64)) (.imm (.int64 0x12345678))),
  .regular .W64 .W64 (.test (.reg (.low .r10 .W64)) (.imm (.int64 7))),
  .regular .W64 .W32 (.test (.reg (.low .rcx .W32)) (.imm (.int64 0xff))),
  .regular .W64 .W32 (.test (.reg (.low .rax .W32)) (.imm (.int64 0x80000000))),
  .regular .W64 .W32 (.inc (.reg (.low .r9 .W32))),
  .regular .W64 .W32 (.not (.reg (.low .rsi .W32))),
  .regular .W64 .W32 (.cmovcc .l (.low .r8 .W32) (.reg (.low .rcx .W32))),
  .regular .W64 .W32 (.imul none (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .rbx .W32)))),
  .regular .W64 .W64
    (.imul (some (.reg (.low .rax .W64))) (.reg (.low .rbx .W64)) (.imm (.int64 10))),
  .regular .W64 .W64 (.imul none (.reg (.low .r12 .W64)) (.imm (.int64 1000))),
  .regular .W64 .W32
    (.imul (some (.reg (.low .r8 .W32))) (.reg (.low .rcx .W32)) (.imm (.int64 (-5)))),
  .regular .W64 .W32 (.imul none (.reg (.low .rax .W32)) (.imm (.int64 100000)))]

/-- `Enc.enc`'s bytes of `e1Instrs` at `0x401000`, default hint. -/
def e1Bytes : List (List Nat) :=
  [[72, 17, 216], [41, 216], [76, 25, 201], [68, 17, 210], [65, 25, 243], [72, 131, 215, 5],
   [72, 29, 232, 3, 0, 0], [65, 131, 208, 253], [29, 112, 17, 1, 0], [72, 19, 68, 36, 8],
   [76, 27, 100, 205, 0], [68, 33, 235], [65, 57, 206], [73, 131, 207, 64], [72, 131, 240, 255],
   [129, 198, 44, 1, 0, 0], [131, 232, 7], [129, 231, 255, 0, 0, 0], [65, 129, 241, 69, 35, 1, 0],
   [72, 169, 120, 86, 52, 18], [73, 247, 194, 7, 0, 0, 0], [247, 193, 255, 0, 0, 0],
   [169, 0, 0, 0, 128], [65, 255, 193], [247, 214], [68, 15, 76, 193], [15, 175, 211],
   [72, 107, 195, 10], [77, 105, 228, 232, 3, 0, 0], [68, 107, 193, 251],
   [105, 192, 160, 134, 1, 0]]

/-- The E1 test program at `0x401000`. -/
def e1Image : Image := ⟨0x401000, e1Instrs.map .instr, e1Bytes, []⟩

theorem e1_noWrap : e1Image.NoWrap := by decide +kernel

/-- The `Host` of the E1 test program. -/
@[instance_reducible] def e1Host : Host := e1Image.host e1_noWrap

theorem e1_check : e1Image.check = true := by decide +kernel

/-- EXTEND-ABC §2.3 (2): the encoder accepts every E1 form at its address and size. -/
theorem e1_encodable : @Encodable e1Host Enc.enc (fun _ => {}) :=
  e1Image.encodable e1_noWrap e1_check

/-- Every instruction of the E1 test program passes the E1 classifiers. -/
theorem e1_classified :
    Classify.allInstrs (fun i => AluCarry.aluCarryB i || Reg32.reg32B i) e1Image.prog = true := by
  decide +kernel

/-- EXTEND-ABC §2.3 (1): the E1 test program is over `S_ext`. -/
theorem e1_progIn : ProgIn S_ext e1Image.prog := by
  refine Classify.progIn_of_all (fun i hi => ?_) e1_classified
  rcases Bool.or_eq_true_iff.mp hi with h | h
  · exact aluCarry_le_ext i (AluCarry.aluCarryB_sound h)
  · exact reg32_le_ext i (Reg32.reg32B_sound h)

/-- The E1 classifiers reject forms outside E1 that are close to it: `adc` at 8 bits, `adc` with a
memory destination, `sbb r32, m32`, and memory or narrow variants of the A-16 forms (`test` with a
memory operand, `inc`/`not` at 16 bits, `cmovcc`/`imul` with a memory source, `imul r16, imm`,
`inc r64` and `not r64`, which belong to batch `AluImm`). -/
theorem e1_rejects :
    ([.regular .W64 .W8 (.adc (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rbx .W8)))),
      .regular .W64 .W64 (.adc (.mem ⟨some (.reg .rbx), none, .int64 0⟩)
        (.regOrMem (.reg (.low .rax .W64)))),
      .regular .W64 .W32 (.sbb (.reg (.low .rax .W32))
        (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 0⟩))),
      .regular .W64 .W32 (.test (.mem ⟨some (.reg .rbx), none, .int64 0⟩) (.imm (.int64 1))),
      .regular .W64 .W16 (.inc (.reg (.low .rax .W16))),
      .regular .W64 .W16 (.not (.reg (.low .rax .W16))),
      .regular .W64 .W64 (.inc (.reg (.low .rax .W64))),
      .regular .W64 .W64 (.not (.reg (.low .rax .W64))),
      .regular .W64 .W32 (.cmovcc .e (.low .rax .W32)
        (.mem ⟨some (.reg .rbx), none, .int64 0⟩)),
      .regular .W64 .W32 (.imul none (.reg (.low .rax .W32))
        (.regOrMem (.mem ⟨some (.reg .rbx), none, .int64 0⟩))),
      .regular .W64 .W32 (.imul (some (.reg (.low .rax .W32)))
        (.mem ⟨some (.reg .rbx), none, .int64 0⟩) (.imm (.int64 3))),
      .regular .W64 .W16 (.imul none (.reg (.low .rax .W16)) (.imm (.int64 3)))] : List Instr).all
      (fun i => !(AluCarry.aluCarryB i || Reg32.reg32B i)) = true := by
  decide +kernel

end KrakenRefinement.Ext
