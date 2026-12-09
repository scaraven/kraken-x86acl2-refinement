import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Rmw.Sound

/-!
# Stage S4 (read-modify-write): the ALU batch in `S_ext`, and its classifier on a test program

* `rmwAlu_le_ext`: `S_rmwAlu ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_rmwAlu`: `ProgIn S_ext p` from the Boolean classifier `rmwAluB`;
* `rmwAluProg`: 22 instructions, every (operation, kind) of the batch at least once
  (`op [m], r` ×7, `op r, [m]` ×7, `op [m], imm` ×8) and every width at least four times; the
  immediate encodings `80`, `66 81`, `83` (W32), `48 81`, `66 83` (with a value in
  `[0xFF80, 0xFFFF]`), `48 83`, `F7`, `F6`; the memory operands `[b]`, `[b + d8]`, `[b + d32]`,
  `[b + x*s + d]` with scales 1, 2, 4, 8, the bases `rsp` (SIB), `rbp` and `r13` (forced
  displacement) and `r12`; the registers `ah`, `sil` (REX-only), `r8b`..`r15`.
  `rmwAluProg_classified` checks it by kernel evaluation and `rmwAluB_rejects` checks that the
  classifier rejects neighbouring forms outside the batch.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.Rmw.Classify

/-- The batch `S_rmwAlu` is contained in `S_ext`. -/
theorem rmwAlu_le_ext : ∀ i, S_rmwAlu i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_rmwAlu {p : Program} (h : allInstrs rmwAluB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono rmwAlu_le_ext (progIn_of_all (fun _ => rmwAluB_sound) h)

/-- `[b + ix + d]`. -/
abbrev rmwM (b : Reg64) (ix : Option AddrIndex) (d : Int) : AddrExpr :=
  ⟨some (.reg b), ix, .int64 (Int64.ofInt d)⟩

/-- 22 instructions of `S_rmwAlu`. -/
def rmwAluProg : Program :=
  [.instr (.regular .W64 .W32 (.add (.mem (rmwM .rsi none 0)) (.reg (.low .rax .W32)))),
   .instr (.regular .W64 .W8 (.or (.mem (rmwM .rdi (some ⟨.rcx, .W32⟩) 8)) (.reg .ah))),
   .instr (.regular .W64 .W16 (.and (.mem (rmwM .rbx none (-4))) (.reg (.low .r9 .W16)))),
   .instr (.regular .W64 .W64 (.sub (.mem (rmwM .r12 (some ⟨.rdx, .W64⟩) 0x100))
     (.reg (.low .rax .W64)))),
   .instr (.regular .W64 .W32 (.xor (.mem (rmwM .rbp none 0)) (.reg (.low .rcx .W32)))),
   .instr (.regular .W64 .W8 (.cmp (.mem (rmwM .rsp none 8)) (.reg (.low .rsi .W8)))),
   .instr (.regular .W64 .W64 (.test (.mem (rmwM .r13 none 0)) (.reg (.low .r15 .W64)))),
   .instr (.regular .W64 .W8 (.add (.reg (.low .r8 .W8)) (.mem (rmwM .rsi none 3)))),
   .instr (.regular .W64 .W16 (.or (.reg (.low .rax .W16)) (.mem (rmwM .rdi (some ⟨.rbx, .W16⟩) 0)))),
   .instr (.regular .W64 .W32 (.and (.reg (.low .r10 .W32)) (.mem (rmwM .rsi none 0x40)))),
   .instr (.regular .W64 .W64 (.sub (.reg (.low .rax .W64)) (.mem (rmwM .rsi none 0)))),
   .instr (.regular .W64 .W8 (.xor (.reg (.low .rbx .W8)) (.mem (rmwM .rdi none 0)))),
   .instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.mem (rmwM .rbx (some ⟨.rcx, .W8⟩) 0x7f)))),
   .instr (.regular .W64 .W32 (.test (.reg (.low .rdx .W32)) (.mem (rmwM .rsi none 0)))),
   .instr (.regular .W64 .W8 (.add (.mem (rmwM .rsi none 0)) (.imm (.int64 5)))),
   .instr (.regular .W64 .W16 (.or (.mem (rmwM .rdi none 0)) (.imm (.int64 0x1234)))),
   .instr (.regular .W64 .W32 (.and (.mem (rmwM .rbx none 0)) (.imm (.int64 (-2))))),
   .instr (.regular .W64 .W64 (.sub (.mem (rmwM .rsi none 8)) (.imm (.int64 0x12345678)))),
   .instr (.regular .W64 .W16 (.xor (.mem (rmwM .rsi none 0)) (.imm (.int64 0xFFF0)))),
   .instr (.regular .W64 .W64 (.cmp (.mem (rmwM .rsp none 0)) (.imm (.int64 (-1))))),
   .instr (.regular .W64 .W32 (.test (.mem (rmwM .rsi none 0)) (.imm (.int64 0x80000000)))),
   .instr (.regular .W64 .W8 (.test (.mem (rmwM .rsi none 0)) (.imm (.int64 1))))]

/-- The classifier accepts every instruction of `rmwAluProg` (and none is `pop rsp`). -/
theorem rmwAluProg_classified : allInstrs rmwAluB rmwAluProg = true := by decide +kernel

theorem rmwAluProg_progIn : ProgIn S_ext rmwAluProg :=
  progIn_ext_of_rmwAlu rmwAluProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover: `adc`/`sbb`
memory forms, address size 32, a rip-relative or base-less operand, register forms, `mov`. -/
theorem rmwAluB_rejects :
    [Instr.regular .W64 .W32 (.adc (.mem (rmwM .rsi none 0)) (.reg (.low .rax .W32))),
     .regular .W64 .W8 (.sbb (.reg (.low .rax .W8)) (.mem (rmwM .rsi none 0))),
     .regular .W32 .W32 (.add (.mem (rmwM .rsi none 0)) (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.add (.mem ⟨some .rip, none, .int64 0⟩) (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.add (.mem ⟨none, some ⟨.rcx, .W32⟩, .int64 0⟩) (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.add (.reg (.low .rbx .W32)) (.reg (.low .rax .W32))),
     .regular .W64 .W32 (.mov (.mem (rmwM .rsi none 0)) (.reg (.low .rax .W32)))].all
      (fun i => !rmwAluB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
