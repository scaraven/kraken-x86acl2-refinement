import KrakenRefinement.Sim.Forms.Reg32.RR32
import KrakenRefinement.Sim.Forms.Reg32.RI
import KrakenRefinement.Sim.Forms.Reg32.Test
import KrakenRefinement.Sim.Forms.Reg32.Unary
import KrakenRefinement.Sim.Forms.Reg32.Cmov
import KrakenRefinement.Sim.Forms.Reg32.Imul

/-!
# Batch `Reg32` (EXTEND-ABC §1.1 A-16): the instruction set `S_reg32`

All seventeen A-16 forms: `sub`, `and`, `cmp` on two 32-bit registers (`Reg32/RR32.lean`);
`or`/`xor r64, imm` and `add`/`sub`/`and`/`xor r32, imm` (`Reg32/RI.lean`); `test r64/r32, imm`
(`Reg32/Test.lean`); `inc r32`, `not r32` (`Reg32/Unary.lean`); `cmovcc r32, r32`
(`Reg32/Cmov.lean`); `imul r32, r32` and `imul r64/r32, r, imm` (`Reg32/Imul.lean`).
`instrSim_reg32` is the one-step simulation for every form here, assembled with `instrSim_or`.

Shared with batch `AluCarry`: the digit-generic immediate starts `alu_ri64_startG`,
`alu_ri32_startG` (`Sim/Forms/AluCarry/RiStart.lean`) and the accumulator runs of
`Model/Forms/AluCarry/Acc.lean` (`IsAccG`, `accNumG`, which include `A9` for `test`). They were
written for both batches; they sit under `AluCarry/` and in the namespaces `Sim.AluImm`/
`Model.AluImm` of the lemmas they copy, so `Reg32/RI.lean` and `Reg32/Test.lean` import them
from there.
-/

namespace KrakenRefinement.Sim.Reg32

/-- The instructions of batch `Reg32`. -/
def S_reg32 (i : Instr) : Prop :=
  SubRR32 i ∨ AndRR32 i ∨ CmpRR32 i ∨ OrRI64 i ∨ XorRI64 i ∨
    AddRI32 i ∨ SubRI32 i ∨ AndRI32 i ∨ XorRI32 i ∨
    TestRI64 i ∨ TestRI32 i ∨ Inc32 i ∨ Not32 i ∨ Cmov32 i ∨ Imul32 i ∨ ImulRI64 i ∨
    ImulRI32 i

/-- One-step simulation (`InstrSimFor Enc.enc`) for every form of batch `Reg32` (`S_reg32`). -/
theorem instrSim_reg32 : InstrSimFor Enc.enc S_reg32 :=
  instrSim_or instrSim_subRR32 <|
    instrSim_or instrSim_andRR32 <|
    instrSim_or instrSim_cmpRR32 <|
    instrSim_or instrSim_orRI64 <|
    instrSim_or instrSim_xorRI64 <|
    instrSim_or instrSim_addRI32 <|
    instrSim_or instrSim_subRI32 <|
    instrSim_or instrSim_andRI32 <|
    instrSim_or instrSim_xorRI32 <|
    instrSim_or instrSim_testRI64 <|
    instrSim_or instrSim_testRI32 <|
    instrSim_or instrSim_inc32 <|
    instrSim_or instrSim_not32 <|
    instrSim_or instrSim_cmov32 <|
    instrSim_or instrSim_imul32 <|
    instrSim_or instrSim_imulRI64 instrSim_imulRI32

end KrakenRefinement.Sim.Reg32
