import KrakenRefinement.Sim.Forms.Unary2.Neg
import KrakenRefinement.Sim.Forms.Unary2.Dec
import KrakenRefinement.Sim.Forms.Unary2.Mul

/-!
# Stage E2 (`Unary2`): the batch `S_unary2` (EXTEND-ABC §1.1 A-2, A-3)

The disjunction of the eight forms `neg`, `dec`, `mul`, one-operand `imul`, each on a 64-bit and
a 32-bit register (`Neg64` … `Imul1_32`), and `instrSim_unary2`, the one-step simulation for all
of them, assembled with `instrSim_or`. The batch enters `S_ext` through `S_A`
(`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Unary2

/-- The instructions of batch E2. -/
def S_unary2 (i : Instr) : Prop :=
  Neg64 i ∨ Neg32 i ∨ Dec64 i ∨ Dec32 i ∨ Mul64 i ∨ Mul32 i ∨ Imul1_64 i ∨ Imul1_32 i

theorem instrSim_unary2 : InstrSimFor Enc.enc S_unary2 :=
  instrSim_or instrSim_neg64 <| instrSim_or instrSim_neg32 <| instrSim_or instrSim_dec64 <|
    instrSim_or instrSim_dec32 <| instrSim_or instrSim_mul64 <| instrSim_or instrSim_mul32 <|
    instrSim_or instrSim_imul1_64 instrSim_imul1_32

end KrakenRefinement.Sim.Unary2
