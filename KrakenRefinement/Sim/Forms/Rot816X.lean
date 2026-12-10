import KrakenRefinement.Sim.Forms.Rot816X.Forms
import KrakenRefinement.Sim.Forms.Rot816X.Classify

/-!
# Stage P4 (round 4): the instruction set `S_rot816X`

The 8- and 16-bit `rol`, `ror`, `rcl`, `rcr` of a low byte or 16-bit register at every count:
by an immediate (any value, including the masked counts above the rotation width that stage E7's
`S_rot816` leaves out) and by `cl`. These were excluded for model defect I-6, fixed in the
translator in stage P4. `instrSim_rot816X` is the one-step simulation, assembled with
`instrSim_or`.
-/

namespace KrakenRefinement.Sim.Rot816X

/-- The instructions of stage P4's register batch: narrow rotates at every count. -/
def S_rot816X (i : Instr) : Prop :=
  RolI8X i ∨ RolCL8 i ∨ RorI8X i ∨ RorCL8 i ∨
    RclI8X i ∨ RclCL8 i ∨ RcrI8X i ∨ RcrCL8 i ∨
    RolI16X i ∨ RolCL16 i ∨ RorI16X i ∨ RorCL16 i ∨
    RclI16X i ∨ RclCL16 i ∨ RcrI16X i ∨ RcrCL16 i

theorem instrSim_rot816X : InstrSimFor Enc.enc S_rot816X :=
  instrSim_or instrSim_rolI8X <|
  instrSim_or instrSim_rolCL8 <|
  instrSim_or instrSim_rorI8X <|
  instrSim_or instrSim_rorCL8 <|
  instrSim_or instrSim_rclI8X <|
  instrSim_or instrSim_rclCL8 <|
  instrSim_or instrSim_rcrI8X <|
  instrSim_or instrSim_rcrCL8 <|
  instrSim_or instrSim_rolI16X <|
  instrSim_or instrSim_rolCL16 <|
  instrSim_or instrSim_rorI16X <|
  instrSim_or instrSim_rorCL16 <|
  instrSim_or instrSim_rclI16X <|
  instrSim_or instrSim_rclCL16 <|
  instrSim_or instrSim_rcrI16X <|
  instrSim_rcrCL16

end KrakenRefinement.Sim.Rot816X
