import KrakenRefinement.Sim.Forms.Add
import KrakenRefinement.Sim.Forms.MovLoad
import KrakenRefinement.Sim.Forms.MovStore
import KrakenRefinement.Sim.Forms.Jcc
import KrakenRefinement.Sim.Forms.Call
import KrakenRefinement.Sim.Forms.Ret
import KrakenRefinement.Sim.Forms.MovIdx

/-!
# Layer (b) for the six pilot forms

`S_pilot` is the union of the per-form predicates (`AddRR`, `MovLoad`, `MovStore`, `Jcc`,
`Call`, `Ret`, and the indexed memory forms `MovLoadIdx`, `MovStoreIdx`); each has its own `InstrSimFor` theorem in `Sim/Forms/`. Combining them with
`instrSim_or` gives the obligation for `S_pilot`, and the frozen reductions of `Glue/Reduction`
and `Statement/Main` turn it into `StepSimFor` and `RefinementFor` for the encoder `Enc.enc`.
-/

namespace KrakenRefinement.Sim

/-- The pilot instruction set: `add r64, r64`; `mov r64, [b + e]`; `mov [b + e], r64`;
`jcc label`; `call e` (relative); `ret`; `mov r64, [b + x*s + e]`; `mov [b + x*s + e], r64`.
See the per-form predicates for the exact shapes. -/
def S_pilot (i : Instr) : Prop :=
  AddRR i ∨ MovLoad i ∨ MovStore i ∨ Jcc i ∨ Call i ∨ Ret i ∨ MovLoadIdx i ∨ MovStoreIdx i

theorem instrSim_pilot : InstrSimFor Enc.enc S_pilot :=
  instrSim_or instrSim_add <| instrSim_or instrSim_movLoad <| instrSim_or instrSim_movStore <|
    instrSim_or instrSim_jcc <| instrSim_or instrSim_call <| instrSim_or instrSim_ret <|
    instrSim_or instrSim_movLoadIdx instrSim_movStoreIdx

theorem stepSim_pilot : StepSimFor Enc.enc S_pilot :=
  stepSim_of_instrSim instrSim_pilot

theorem refinement_pilot : RefinementFor Enc.enc S_pilot :=
  refinement_of_stepSim Enc.enc S_pilot stepSim_pilot

end KrakenRefinement.Sim
