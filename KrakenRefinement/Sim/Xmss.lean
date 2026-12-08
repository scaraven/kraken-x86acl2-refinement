import KrakenRefinement.Sim.Pilot
import KrakenRefinement.Sim.Lib.Lib7
import KrakenRefinement.Sim.Forms.AluReg
import KrakenRefinement.Sim.Forms.AluImm
import KrakenRefinement.Sim.Forms.MemAlu
import KrakenRefinement.Sim.Forms.NarrowMem
import KrakenRefinement.Sim.Forms.Control
import KrakenRefinement.Sim.Forms.NopAlign

/-!
# `S_xmss`: the instruction set of the leanXMSS programs (`doc/evidence/stageC-plan.md` §3)

`S_xmss` is the union of the pilot set, the Stage C1 library `S_lib7` and the six Stage C2
batches. Each disjunct comes with its own `InstrSimFor Enc.enc` theorem, proved in its own module
for every register, hint and value; `instrSim_or` combines them, and the reductions of
`Glue/Reduction.lean` and `Statement/Main.lean` give `StepSimFor` and `RefinementFor`.
Every instruction of the eight vendored programs is in `S_xmss` (`Programs/ProgInXmss.lean`).
-/

namespace KrakenRefinement.Sim

open AluReg AluImm MemAlu NarrowMem Control NopAlign in
/-- The instructions of the leanXMSS programs: the pilot, the C1 library and batches B1 to B6. -/
def S_xmss (i : Instr) : Prop :=
  S_pilot i ∨ S_lib7 i ∨ S_aluReg i ∨ S_aluImm i ∨ S_memAlu i ∨ S_narrowMem i ∨ S_control i ∨
    S_nopAlign i

open AluReg AluImm MemAlu NarrowMem Control NopAlign in
/-- Every instruction of `S_xmss` is simulated, from the eight disjuncts' theorems. -/
theorem instrSim_xmss : InstrSimFor Enc.enc S_xmss :=
  instrSim_or instrSim_pilot <| instrSim_or instrSim_lib7 <| instrSim_or instrSim_aluReg <|
    instrSim_or instrSim_aluImm <| instrSim_or instrSim_memAlu <|
    instrSim_or instrSim_narrowMem <| instrSim_or instrSim_control instrSim_nopAlign

/-- One Kraken step of a program over `S_xmss` is matched by the model. -/
theorem stepSim_xmss : StepSimFor Enc.enc S_xmss :=
  stepSim_of_instrSim instrSim_xmss

/-- Kraken's semantics refines the model on every program over `S_xmss`. -/
theorem refinement_xmss : RefinementFor Enc.enc S_xmss :=
  refinement_of_stepSim Enc.enc S_xmss stepSim_xmss

end KrakenRefinement.Sim
