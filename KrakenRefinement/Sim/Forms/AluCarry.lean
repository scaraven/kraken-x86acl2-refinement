import KrakenRefinement.Sim.Forms.AluCarry.RR64
import KrakenRefinement.Sim.Forms.AluCarry.RR32
import KrakenRefinement.Sim.Forms.AluCarry.RI
import KrakenRefinement.Sim.Forms.AluCarry.RM64

/-!
# Batch `AluCarry` (EXTEND-ABC §1.1 A-1): the instruction set `S_aluCarry`

`adc` and `sbb` on two registers (64 and 32 bits), with an immediate (64 and 32 bits) and with
a 64-bit memory source at address size 64 (base+disp, base+index). `instrSim_aluCarry` is the
one-step simulation for all ten forms, assembled with `instrSim_or`.
-/

namespace KrakenRefinement.Sim.AluCarry

/-- The instructions of batch `AluCarry`. -/
def S_aluCarry (i : Instr) : Prop :=
  AdcRR64 i ∨ SbbRR64 i ∨ AdcRR32 i ∨ SbbRR32 i ∨ AdcRI64 i ∨
    SbbRI64 i ∨ AdcRI32 i ∨ SbbRI32 i ∨ AdcRM64 i ∨ SbbRM64 i

/-- One-step simulation (`InstrSimFor Enc.enc`) for
  every form of batch `AluCarry` (`S_aluCarry`). -/
theorem instrSim_aluCarry : InstrSimFor Enc.enc S_aluCarry :=
  instrSim_or instrSim_adcRR64 <|
    instrSim_or instrSim_sbbRR64 <|
    instrSim_or instrSim_adcRR32 <|
    instrSim_or instrSim_sbbRR32 <|
    instrSim_or instrSim_adcRI64 <|
    instrSim_or instrSim_sbbRI64 <|
    instrSim_or instrSim_adcRI32 <|
    instrSim_or instrSim_sbbRI32 <|
    instrSim_or instrSim_adcRM64 instrSim_sbbRM64

end KrakenRefinement.Sim.AluCarry
