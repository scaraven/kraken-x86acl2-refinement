import KrakenRefinement.Sim.Forms.Shift2.Forms64
import KrakenRefinement.Sim.Forms.Shift2.Forms32

/-!
# Batch E3 (`S_shift2`): the instruction set `S_shift2`

The 27 forms of A-4 and A-5 (`doc/design/EXTEND-ABC.md` §1.1), all on registers:
* A-4, 64 bits: `sar`/`ror r64, imm8|cl`, `rol r64, cl`, `shld r64, r64, imm8|cl`,
  `shrd r64, r64, imm8`;
* A-4, 32 bits: `sar`/`ror r32, imm8|cl`, `rol`/`shl`/`shr r32, cl`,
  `shld`/`shrd r32, r32, imm8|cl`;
* A-5: `rcl`/`rcr r64|r32, imm8|cl`.
`instrSim_shift2` is the one-step simulation for all of them, assembled with `instrSim_or`.
The 8- and 16-bit rotates are not here (B-2, stage E7).
-/

namespace KrakenRefinement.Sim.Shift2

/-- The instructions of batch E3 (A-4, A-5). -/
def S_shift2 (i : Instr) : Prop :=
  SarI64 i ∨ SarCL64 i ∨ RorI64 i ∨ RorCL64 i ∨ RolCL64 i ∨ ShldI64 i ∨ ShldCL64 i ∨ ShrdI64 i ∨
    SarI32 i ∨ SarCL32 i ∨ RorI32 i ∨ RorCL32 i ∨ RolCL32 i ∨ ShlCL32 i ∨ ShrCL32 i ∨ ShldI32 i ∨
    ShldCL32 i ∨ ShrdI32 i ∨ ShrdCL32 i ∨ RclI64 i ∨ RclCL64 i ∨ RcrI64 i ∨ RcrCL64 i ∨ RclI32 i ∨
    RclCL32 i ∨ RcrI32 i ∨ RcrCL32 i

theorem instrSim_shift2 : InstrSimFor Enc.enc S_shift2 :=
  instrSim_or instrSim_sarI64 <|
    instrSim_or instrSim_sarCL64 <|
    instrSim_or instrSim_rorI64 <|
    instrSim_or instrSim_rorCL64 <|
    instrSim_or instrSim_rolCL64 <|
    instrSim_or instrSim_shldI64 <|
    instrSim_or instrSim_shldCL64 <|
    instrSim_or instrSim_shrdI64 <|
    instrSim_or instrSim_sarI32 <|
    instrSim_or instrSim_sarCL32 <|
    instrSim_or instrSim_rorI32 <|
    instrSim_or instrSim_rorCL32 <|
    instrSim_or instrSim_rolCL32 <|
    instrSim_or instrSim_shlCL32 <|
    instrSim_or instrSim_shrCL32 <|
    instrSim_or instrSim_shldI32 <|
    instrSim_or instrSim_shldCL32 <|
    instrSim_or instrSim_shrdI32 <|
    instrSim_or instrSim_shrdCL32 <|
    instrSim_or instrSim_rclI64 <|
    instrSim_or instrSim_rclCL64 <|
    instrSim_or instrSim_rcrI64 <|
    instrSim_or instrSim_rcrCL64 <|
    instrSim_or instrSim_rclI32 <|
    instrSim_or instrSim_rclCL32 <|
    instrSim_or instrSim_rcrI32 <|
    instrSim_rcrCL32

end KrakenRefinement.Sim.Shift2
