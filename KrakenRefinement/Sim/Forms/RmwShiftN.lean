import KrakenRefinement.Sim.Forms.Rmw.ShiftMemN
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage S4 (read-modify-write): the batch `S_rmwShiftN`

`S_rmwShiftN`: `rol ror rcl rcr shl shr sar [m], count` (`SOp`) at widths 8 and 16, address size
64, memory operand `[b + ix + e]`, with the counts `NCount` admits: any count (1, `imm8`, `cl`)
for `shl shr sar`; a literal `imm8` with masked value at most 8/16 (`rol ror`) or 9/17
(`rcl rcr`) for the rotates (issue I-6; round 4 stage P4 fixed it and adds every count in
`S_rmwShiftNAll`). `instrSim_rmwShiftN` is the one-step simulation, from
`instrSim_sopMN` and the fourteen agreement lemmas (`sagree_*8`, `sagree_*16`). The batch enters
`S_ext` through `S_A` (`KR/Ext/Set.lean`), after `S_rmwShift`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Sim.Rmw

open KrakenRefinement.Sim.Narrow

/-- The width of a narrow group-2 memory cell of the batch: 16 if `W`, else 8. -/
def sopWN (W : Bool) : Width := if W then .W16 else .W8

theorem sagreeN_all [SailChoice] (o : SOp) (W : Bool) : SAgreeN o (sopWN W) := by
  cases o <;> cases W
  · exact sagree_rol8
  · exact sagree_rol16
  · exact sagree_ror8
  · exact sagree_ror16
  · exact sagree_rcl8
  · exact sagree_rcl16
  · exact sagree_rcr8
  · exact sagree_rcr16
  · exact sagree_shl8
  · exact sagree_shl16
  · exact sagree_shr8
  · exact sagree_shr16
  · exact sagree_sar8
  · exact sagree_sar16

/-- The narrow group-2 memory forms of stage S4. -/
def S_rmwShiftN (i : Instr) : Prop :=
  ∃ (p : SOp × Bool), SopMN p.1 (sopWN p.2) i

theorem instrSim_rmwShiftN : InstrSimFor Enc.enc S_rmwShiftN :=
  instrSim_exists fun p =>
    instrSim_sopMN p.1 (sopWN p.2) (by cases p.2 <;> simp [sopWN]) (sagreeN_all p.1 p.2)

end KrakenRefinement.Sim.Rmw
