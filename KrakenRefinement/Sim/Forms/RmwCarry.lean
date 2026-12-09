import KrakenRefinement.Sim.Forms.Rmw.Carry
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage S4 (read-modify-write): the batch `S_rmwCarry`

`S_rmwCarry`: the memory forms of `adc` and `sbb` (`COp`) at widths 8, 16, 32 and 64, address
size 64, memory operand `[b + ix + e]` (a base register, an optional index, a displacement):
`op [m], r` (`CopMR`), `op r, [m]` (`CopRM`), `op [m], imm` (`CopMI`, every immediate the
encoder accepts: `80`, `81`, `83`). `instrSim_rmwCarry` is the one-step simulation. The batch
enters `S_ext` through `S_A` (`KR/Ext/Set.lean`), after `S_rmwAlu`.
-/

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- The `adc`/`sbb` memory forms of stage S4. -/
def S_rmwCarry (i : Instr) : Prop :=
  ∃ (p : COp × Width), CopMR p.1 p.2 i ∨ CopRM p.1 p.2 i ∨ CopMI p.1 p.2 i

theorem instrSim_rmwCarry : InstrSimFor Enc.enc S_rmwCarry := by
  refine instrSim_exists fun p => ?_
  exact instrSim_or (instrSim_copMR p.1 p.2)
    (instrSim_or (instrSim_copRM p.1 p.2) (instrSim_copMI p.1 p.2))

end KrakenRefinement.Sim.Rmw
