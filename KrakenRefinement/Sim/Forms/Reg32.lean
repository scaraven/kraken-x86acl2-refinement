import KrakenRefinement.Sim.Forms.Reg32.RR32
import KrakenRefinement.Sim.Forms.Reg32.RI

/-!
# Batch `Reg32` (EXTEND-ABC §1.1 A-16): the instruction set `S_reg32`

The landed part of A-16: `sub`, `and`, `cmp` on two 32-bit registers, `or`/`xor r64, imm` and
`add`/`sub`/`and`/`xor r32, imm`. The other eight A-16 forms (`test r64/r32, imm`, `inc r32`,
`not r32`, `cmovcc r32`, `imul r32, r32`, `imul r64/r32, r, imm`) are not in this predicate
(EXTEND-ABC §5.1 status). `instrSim_reg32` is the one-step simulation for every form here,
assembled with `instrSim_or`.
-/

namespace KrakenRefinement.Sim.Reg32

/-- The instructions of batch `Reg32`. -/
def S_reg32 (i : Instr) : Prop :=
  SubRR32 i ∨ AndRR32 i ∨ CmpRR32 i ∨ OrRI64 i ∨ XorRI64 i ∨
    AddRI32 i ∨ SubRI32 i ∨ AndRI32 i ∨ XorRI32 i

theorem instrSim_reg32 : InstrSimFor Enc.enc S_reg32 :=
  instrSim_or instrSim_subRR32 <|
    instrSim_or instrSim_andRR32 <|
    instrSim_or instrSim_cmpRR32 <|
    instrSim_or instrSim_orRI64 <|
    instrSim_or instrSim_xorRI64 <|
    instrSim_or instrSim_addRI32 <|
    instrSim_or instrSim_subRI32 <|
    instrSim_or instrSim_andRI32 instrSim_xorRI32

end KrakenRefinement.Sim.Reg32
