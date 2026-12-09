import KrakenRefinement.Sim.Forms.MemIx.MovMI
import KrakenRefinement.Sim.Forms.MemIx.Mov32Xor
import KrakenRefinement.Sim.Forms.MemIx.Mov64

/-!
# Stage S2 (`MemIx`): the batch `S_memIx` (EXTEND-ABC §1.7 "Addressing modes", residue (a))

The memory forms that were proved only at base+disp, now with a base register and an optional
index register (`ix : Option AddrIndex`, any index register and any scale; the predicates admit
an `rsp` index, which has no encoding, so `Encodable` rules it out) at address size 64:
* `MovLoad32Ix`, `MovStore32Ix`: `mov r32, m` and `mov m, r32` (`MemIx/Mov32Xor.lean`);
* `MovMI64Ix`, `MovMI32Ix`, `MovMI16Ix`, `MovMI8Ix`: `mov m, imm` (`MemIx/MovMI.lean`);
* `XorMR64Ix`: `xor m, r64` (`MemIx/Mov32Xor.lean`);
and, adding no instruction to `S_ext`, `MovLoad64Ix`/`MovStore64Ix` (`MemIx/Mov64.lean`), the
64-bit `mov` load and store as one predicate each. `instrSim_memIx` is the one-step simulation for
all of them. The batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`). Rip-relative and
base-less operands are not admitted.
-/

namespace KrakenRefinement.Sim.MemIx

/-- The instructions of stage S2. -/
def S_memIx (i : Instr) : Prop :=
  MovLoad32Ix i ∨ MovStore32Ix i ∨ MovMI64Ix i ∨ MovMI32Ix i ∨ MovMI16Ix i ∨
  MovMI8Ix i ∨ XorMR64Ix i ∨ MovLoad64Ix i ∨ MovStore64Ix i

theorem instrSim_memIx : InstrSimFor Enc.enc S_memIx :=
  instrSim_or instrSim_movLoad32Ix <|
  instrSim_or instrSim_movStore32Ix <|
  instrSim_or instrSim_movMI64Ix <|
  instrSim_or instrSim_movMI32Ix <|
  instrSim_or instrSim_movMI16Ix <|
  instrSim_or instrSim_movMI8Ix <|
  instrSim_or instrSim_xorMR64Ix <|
  instrSim_or instrSim_movLoad64Ix instrSim_movStore64Ix

end KrakenRefinement.Sim.MemIx
