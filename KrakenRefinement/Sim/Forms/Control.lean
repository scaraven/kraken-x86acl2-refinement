import KrakenRefinement.Sim.Forms.Control.JmpRel
import KrakenRefinement.Sim.Forms.Control.CallReg
import KrakenRefinement.Sim.Forms.Control.CallGot

/-!
# B5 `Control`: `jmp rel`, `call r64`, `call [rip + e]`

`S_control` is the disjunction of the batch's three form predicates (`doc/evidence/stageC-plan.md`,
section 2, B5) and `instrSim_control` its per-instruction obligation. The Boolean mirror is
`controlB` (`Control/Classify.lean`), proved sound in `Control/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Control

def S_control (i : Instr) : Prop := JmpRel i ∨ CallReg i ∨ CallGot i

theorem instrSim_control : InstrSimFor Enc.enc S_control :=
  instrSim_or instrSim_jmpRel <| instrSim_or instrSim_callReg instrSim_callGot

end KrakenRefinement.Sim.Control
