import KrakenRefinement.Sim.Forms.Rmw.UnaryMem
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage S4 (read-modify-write): the batch `S_rmwUnary`

`S_rmwUnary`: `inc dec neg not [m]` (`UOp`) at widths 8, 16, 32 and 64, address size 64,
memory operand `[b + ix + e]` (a base register, an optional index, a displacement).
`instrSim_rmwUnary` is the one-step simulation. The batch enters `S_ext` through `S_A`
(`KR/Ext/Set.lean`), after `S_rmwCarry`.
-/

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- The unary memory forms of stage S4. -/
def S_rmwUnary (i : Instr) : Prop :=
  ∃ (p : UOp × Width), UopM p.1 p.2 i

theorem instrSim_rmwUnary : InstrSimFor Enc.enc S_rmwUnary :=
  instrSim_exists fun p => instrSim_uopM p.1 p.2

end KrakenRefinement.Sim.Rmw
