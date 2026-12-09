import KrakenRefinement.Sim.Forms.MemSrc.Imul
import KrakenRefinement.Sim.Forms.MemSrc.ImulRmi

/-!
# Stage S5 (`MemSrc`): the batch `S_memSrc`

The fourteen scalar memory-source forms of Stage S5 (EXTEND-2 "Stage S5 as landed"): a read-only
memory operand `[b + e]` or `[b + x*s + e]` (address size 64) and a register destination.
`movsx r32 <- m8/m16`, `movzx r64 <- m8/m16` (`Sim/Forms/MemSrc/Movx.lean`), `cmovcc r, m` at 64/32
(`Cmov.lean`), `mul m`, one-operand `imul m` at 64/32 (`Mul.lean`), `imul r, m` at 64/32
(`Imul.lean`) and `imul r, m, imm` at 64/32 (`ImulRmi.lean`). `instrSim_memSrc` assembles them with `instrSim_or`; the batch enters `S_ext`
through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.MemSrc

/-- The instructions of batch S5 (`MemSrc`). -/
def S_memSrc (i : Instr) : Prop :=
  Movsx8M32 i ∨ Movsx16M32 i ∨ Movzx8M64 i ∨ Movzx16M64 i ∨ CmovM64 i ∨ CmovM32 i ∨
    MulM64 i ∨ MulM32 i ∨ Imul1M64 i ∨ Imul1M32 i ∨ ImulRM64 i ∨ ImulRM32 i ∨ ImulRMI64 i ∨
    ImulRMI32 i

theorem instrSim_memSrc : InstrSimFor Enc.enc S_memSrc :=
  instrSim_or instrSim_movsx8M32 <|
    instrSim_or instrSim_movsx16M32 <|
    instrSim_or instrSim_movzx8M64 <|
    instrSim_or instrSim_movzx16M64 <|
    instrSim_or instrSim_cmovM64 <|
    instrSim_or instrSim_cmovM32 <|
    instrSim_or instrSim_mulM64 <|
    instrSim_or instrSim_mulM32 <|
    instrSim_or instrSim_imul1M64 <|
    instrSim_or instrSim_imul1M32 <|
    instrSim_or instrSim_imulRM64 <|
    instrSim_or instrSim_imulRM32 <|
    instrSim_or instrSim_imulRMI64 <|
    instrSim_imulRMI32

end KrakenRefinement.Sim.MemSrc
