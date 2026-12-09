import KrakenRefinement.Sim.Forms.NarrowShift.Forms
import KrakenRefinement.Sim.Forms.NarrowShift.Classify

/-!
# Stage S6 (`S_narrowShift`): the instruction set `S_narrowShift`

The ten narrow shift cells of EXTEND-ABC §1.7's residue (`sar` W8/W16 by imm8 and `cl`; `shl`/
`shr` W16 by imm8; `shl`/`shr` W8/W16 by `cl`), on low-byte and 16-bit registers, every count.
`instrSim_narrowShift` is the one-step simulation, assembled with `instrSim_or`.
-/

namespace KrakenRefinement.Sim.NarrowShift

/-- The instructions of batch S6 (narrow shifts). -/
def S_narrowShift (i : Instr) : Prop :=
  SarI8 i ∨ SarCL8 i ∨ ShlCL8 i ∨ ShrCL8 i ∨
    SarI16 i ∨ SarCL16 i ∨ ShlI16 i ∨ ShlCL16 i ∨
    ShrI16 i ∨ ShrCL16 i

theorem instrSim_narrowShift : InstrSimFor Enc.enc S_narrowShift :=
  instrSim_or instrSim_sarI8 <|
  instrSim_or instrSim_sarCL8 <|
  instrSim_or instrSim_shlCL8 <|
  instrSim_or instrSim_shrCL8 <|
  instrSim_or instrSim_sarI16 <|
  instrSim_or instrSim_sarCL16 <|
  instrSim_or instrSim_shlI16 <|
  instrSim_or instrSim_shlCL16 <|
  instrSim_or instrSim_shrI16 <|
  instrSim_shrCL16

end KrakenRefinement.Sim.NarrowShift
