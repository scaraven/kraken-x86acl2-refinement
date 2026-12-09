import KrakenRefinement.Sim.Forms.NarrowImul.Sim

/-!
# Stage S6 (`S_narrowImul`): two- and three-operand `imul` at width 16

The two 16-bit `imul` cells of EXTEND-ABC §1.7's narrow residue: `imul r16, r16` (`ImulRR16`) and
`imul r16, r16, imm` with its two-operand spelling `imul r16, imm` (`ImulRI16`), any 16-bit
registers, every immediate the encoder accepts. `instrSim_narrowImul` is the one-step simulation.
The batch enters `S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.NarrowImul

/-- The instructions of batch S6 (16-bit two- and three-operand `imul`). -/
def S_narrowImul (i : Instr) : Prop := ImulRR16 i ∨ ImulRI16 i

theorem instrSim_narrowImul : InstrSimFor Enc.enc S_narrowImul :=
  instrSim_or instrSim_imulRR16 instrSim_imulRI16

end KrakenRefinement.Sim.NarrowImul
