import KrakenRefinement.Sim.Forms.Rmw.ShxdMem
import KrakenRefinement.Sim.Forms.RmwShift

/-!
# Stage S4b (read-modify-write): the batch `S_rmwShxd`

`S_rmwShxd`: `shld`/`shrd [m], r, c` (`l = true` for `shld`) at widths 32 and 64, count an `imm8`
or `cl`, address size 64, memory operand `[b + ix + e]` (a base register, an optional index, a
displacement), any source register. `instrSim_rmwShxd` is the one-step simulation, from
`instrSim_shxdM` and the four agreement lemmas (`xagree_all`). The batch enters `S_ext` through
`S_A` (`KR/Ext/Set.lean`), after `S_rmwShiftN`. The 16-bit forms (where a masked count above 16
leaves Kraken's result undefined) are not in the batch.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- The `shld`/`shrd` memory forms of stage S4b: `p.1` is `shld`, `p.2` the 64-bit width. -/
def S_rmwShxd (i : Instr) : Prop :=
  ∃ (p : Bool × Bool), ShxdM p.1 (sopW p.2) i

theorem instrSim_rmwShxd : InstrSimFor Enc.enc S_rmwShxd :=
  instrSim_exists fun p =>
    instrSim_shxdM p.1 (sopW p.2) (by cases p.2 <;> simp [sopW])
      (xagree_all p.1 (sopW p.2) (by cases p.2 <;> simp [sopW]))

end KrakenRefinement.Sim.Rmw
