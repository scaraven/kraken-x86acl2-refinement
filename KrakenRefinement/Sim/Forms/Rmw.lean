import KrakenRefinement.Sim.Forms.Rmw.AluMI
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage S4 (read-modify-write): the batch `S_rmwAlu`

`S_rmwAlu`: the memory forms of `add or and sub xor cmp test` (`BOp`) at widths 8, 16, 32 and 64,
address size 64, memory operand `[b + ix + e]` (a base register, an optional index, a
displacement):
* `op [m], r` (`BopMR`), `op r, [m]` (`BopRM`, for `test` the same encoding as `test [m], r`),
* `op [m], imm` (`BopMI`), every immediate the encoder accepts (`80`, `81`, `83`, `F6`, `F7`).
`instrSim_rmwAlu` is the one-step simulation; every case ends with `rmw_finish` (the memory
destination) or `rr_finish_all` (the register destination). The batch enters `S_ext` through
`S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- The instructions of the ALU part of stage S4. -/
def S_rmwAlu (i : Instr) : Prop :=
  ∃ (p : BOp × Width), BopMR p.1 p.2 i ∨ BopRM p.1 p.2 i ∨ BopMI p.1 p.2 i

theorem instrSim_rmwAlu : InstrSimFor Enc.enc S_rmwAlu := by
  refine instrSim_exists fun p => ?_
  exact instrSim_or (instrSim_bopMR p.1 p.2)
    (instrSim_or (instrSim_bopRM p.1 p.2) (instrSim_bopMI p.1 p.2))

end KrakenRefinement.Sim.Rmw
