import KrakenRefinement.Sim.Forms.T4.ImulM

/-!
# Stage T4 (round 3, `S_t4Mul`): `mul`/`imul` with a memory operand at widths 8 and 16

Six cells, each with the memory operand `[b + e]` or `[b + x*s + e]` at address size 64 (S5's
operand class):
* `NarrowMulM o w` (`Sim/Forms/T4/MulM.lean`): one-operand `mul` and `imul` on a byte and on a
  word in memory (`[REX] F6 /4|/5`, `66 [REX] F7 /4|/5`), four cells;
* `ImulRM16`, `ImulRMI16` (`Sim/Forms/T4/ImulM.lean`): `imul r16, word [m]` (`66 [REX] 0F AF`)
  and `imul r16, word [m], imm` (`66 [REX] 6B ib`, `66 [REX] 69 iw`, every immediate hint).
`instrSim_t4Mul` is the one-step simulation. The batch enters `S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.T4

open KrakenRefinement.Sim.NarrowMul

/-- The instructions of batch T4 (`mul`/`imul` with a memory operand at widths 8 and 16). -/
def S_t4Mul (i : Instr) : Prop :=
  NarrowMulM .mul .W8 i ∨ NarrowMulM .imul .W8 i ∨ NarrowMulM .mul .W16 i ∨
    NarrowMulM .imul .W16 i ∨ ImulRM16 i ∨ ImulRMI16 i

theorem instrSim_t4Mul : InstrSimFor Enc.enc S_t4Mul :=
  instrSim_or (instrSim_nmulM8 .mul) <| instrSim_or (instrSim_nmulM8 .imul) <|
    instrSim_or (instrSim_nmulM16 .mul) <| instrSim_or (instrSim_nmulM16 .imul) <|
      instrSim_or instrSim_imulRM16 instrSim_imulRMI16

end KrakenRefinement.Sim.T4
