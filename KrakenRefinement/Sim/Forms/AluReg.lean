import KrakenRefinement.Sim.Forms.AluReg.Test64
import KrakenRefinement.Sim.Forms.AluReg.Alu32
import KrakenRefinement.Sim.Forms.AluReg.Mov
import KrakenRefinement.Sim.Forms.AluReg.Cmov
import KrakenRefinement.Sim.Forms.AluReg.Imul

/-!
# Batch B1 (`AluReg`): the instruction set `S_aluReg`

The disjunction of the B1 form predicates of `doc/evidence/stageC-plan.md` section 2:
register-register `test` at 64 bits, `or`/`add`/`test` at 32 bits (`AluRR32`), `mov` at 64 and
32 bits, `cmovcc` at 64 bits and two-operand `imul` at 64 bits. `instrSim_aluReg` is the
one-step simulation for all of them, assembled with `instrSim_or`.
-/

namespace KrakenRefinement.Sim.AluReg

/-- The instructions of batch B1. -/
def S_aluReg (i : Instr) : Prop :=
  TestRR64 i ∨ AluRR32 i ∨ MovRR64 i ∨ MovRR32 i ∨ Cmov64 i ∨ Imul64 i

theorem instrSim_aluRR32 : InstrSimFor Enc.enc AluRR32 :=
  instrSim_or instrSim_orRR32 <| instrSim_or instrSim_addRR32 instrSim_testRR32

theorem instrSim_aluReg : InstrSimFor Enc.enc S_aluReg :=
  instrSim_or instrSim_testRR64 <| instrSim_or instrSim_aluRR32 <| instrSim_or instrSim_movRR64 <|
    instrSim_or instrSim_movRR32 <| instrSim_or instrSim_cmov64 instrSim_imul64

end KrakenRefinement.Sim.AluReg
