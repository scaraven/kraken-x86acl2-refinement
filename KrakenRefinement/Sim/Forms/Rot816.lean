import KrakenRefinement.Sim.Forms.Rot816.Forms

/-!
# Stage E7 (`S_rot816`): the instruction set `S_rot816`

Batch B-2 of `doc/design/EXTEND-ABC.md` §1.4: `rol`, `ror`, `rcl`, `rcr` of an 8- or 16-bit
register by a literal count whose masked value (`rotCount`) is at most the rotation width (8 or
16 for `rol`/`ror`, 9 or 17 for `rcl`/`rcr`). Larger literal counts and `%cl` counts are not in
the set (decision D-L (i)): for them the model's rotation was wrong (I-6; fixed in round 4 stage
P4, whose batch `S_rot816X` has them). `instrSim_rot816` is the
one-step simulation for the eight forms, assembled with `instrSim_or`.
-/

namespace KrakenRefinement.Sim.Rot816

/-- The instructions of batch E7 (B-2): narrow rotates at a literal count no larger than the
rotation width. -/
def S_rot816 (i : Instr) : Prop :=
  RolI8 i ∨ RorI8 i ∨ RclI8 i ∨ RcrI8 i ∨
    RolI16 i ∨ RorI16 i ∨ RclI16 i ∨ RcrI16 i

theorem instrSim_rot816 : InstrSimFor Enc.enc S_rot816 :=
  instrSim_or instrSim_rolI8 <|
    instrSim_or instrSim_rorI8 <|
    instrSim_or instrSim_rclI8 <|
    instrSim_or instrSim_rcrI8 <|
    instrSim_or instrSim_rolI16 <|
    instrSim_or instrSim_rorI16 <|
    instrSim_or instrSim_rclI16 <|
    instrSim_rcrI16

end KrakenRefinement.Sim.Rot816
