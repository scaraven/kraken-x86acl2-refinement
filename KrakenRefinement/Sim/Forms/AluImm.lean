import KrakenRefinement.Sim.Forms.AluImm.AluRI64
import KrakenRefinement.Sim.Forms.AluImm.Unary64
import KrakenRefinement.Sim.Forms.AluImm.Shift64
import KrakenRefinement.Sim.Forms.AluImm.AluRI32
import KrakenRefinement.Sim.Forms.AluImm.AluRI8
import KrakenRefinement.Sim.Forms.AluImm.Inc8
import KrakenRefinement.Sim.Forms.AluImm.Shift32
import KrakenRefinement.Sim.Forms.AluImm.Shift8
import KrakenRefinement.Sim.Forms.AluImm.Shrd64

/-!
# Batch B2 (`AluImm`): the instruction set `S_aluImm`

The disjunction of the B2 form predicates of `doc/evidence/stageC-plan.md` section 2:
`add`/`sub`/`and r64, imm` (`AluRI64`), `cmp rax, imm`, `not r64`, `inc r64`, `rol`/`shl`/`shr
r64, imm8` (`ShiftI 64`), `shl`/`shr r64, cl` (`ShiftCL64`), `cmp`/`or r32, imm` (`AluRI32`),
`test`/`and r8, imm8` (`AluRI8`), `inc r8` (`Inc8`), `rol`/`shl`/`shr r32, imm8` (`ShiftI 32`),
`shl`/`shr r8, imm8` (`ShiftI 8`) and `shrd r64, r64, cl` (`Shrd64`). `ShiftI 8 rol` is left out
on a FINDING (`doc/evidence/c2-aluImm.md`). `instrSim_aluImm` is the one-step simulation for all
of them, assembled with `instrSim_or`.
-/

namespace KrakenRefinement.Sim.AluImm

/-- The instructions of batch B2. -/
def S_aluImm (i : Instr) : Prop :=
  AddRI64 i ∨ SubRI64 i ∨ AndRI64 i ∨ CmpRaxImm i ∨ Not64 i ∨ Inc64 i ∨ RolI64 i ∨ ShlI64 i ∨
    ShrI64 i ∨ ShlCL64 i ∨ ShrCL64 i ∨ CmpRI32 i ∨ OrRI32 i ∨ TestRI8 i ∨ AndRI8 i ∨ Inc8 i ∨
    RolI32 i ∨ ShlI32 i ∨ ShrI32 i ∨ ShlI8 i ∨ ShrI8 i ∨ Shrd64 i

theorem instrSim_aluImm : InstrSimFor Enc.enc S_aluImm :=
  instrSim_or instrSim_addRI64 <| instrSim_or instrSim_subRI64 <|
    instrSim_or instrSim_andRI64 <| instrSim_or instrSim_cmpRaxImm <|
    instrSim_or instrSim_not64 <| instrSim_or instrSim_inc64 <| instrSim_or instrSim_rolI64 <|
    instrSim_or instrSim_shlI64 <| instrSim_or instrSim_shrI64 <| instrSim_or instrSim_shlCL64 <|
    instrSim_or instrSim_shrCL64 <| instrSim_or instrSim_cmpRI32 <| instrSim_or instrSim_orRI32 <|
    instrSim_or instrSim_testRI8 <| instrSim_or instrSim_andRI8 <| instrSim_or instrSim_inc8 <|
    instrSim_or instrSim_rolI32 <| instrSim_or instrSim_shlI32 <| instrSim_or instrSim_shrI32 <|
    instrSim_or instrSim_shlI8 <| instrSim_or instrSim_shrI8 instrSim_shrd64

end KrakenRefinement.Sim.AluImm
