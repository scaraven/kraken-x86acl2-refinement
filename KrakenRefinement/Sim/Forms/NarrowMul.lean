import KrakenRefinement.Sim.Forms.NarrowMul.Sim
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage S6 (`S_narrowMul`): one-operand `mul`/`imul` at widths 8 and 16

The four one-operand multiply cells of EXTEND-ABC §1.7's narrow residue: `mul r8`, `imul r8`
(`ax := al * r8`) and `mul r16`, `imul r16` (`dx:ax := ax * r16`), with any register of the width
as the source (`ah`..`bh` included). `instrSim_narrowMul` is the one-step simulation. The batch
enters `S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.NarrowMul

open KrakenRefinement.Sim.Narrow

/-- The instructions of batch S6 (narrow one-operand `mul`/`imul`). -/
def S_narrowMul (i : Instr) : Prop :=
  ∃ o : MOp, NarrowMul o .W8 i ∨ NarrowMul o .W16 i

theorem instrSim_narrowMul : InstrSimFor Enc.enc S_narrowMul := by
  refine instrSim_exists fun o => ?_
  exact instrSim_or (instrSim_nmul8 o) (instrSim_nmul16 o)

end KrakenRefinement.Sim.NarrowMul
