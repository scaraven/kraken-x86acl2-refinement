import KrakenRefinement.Sim.Forms.MemAlu.XorMR
import KrakenRefinement.Sim.Forms.MemAlu.XorRM
import KrakenRefinement.Sim.Forms.MemAlu.Lea

/-!
# Stage C2, batch B3 `MemAlu`: 64-bit memory `xor` and 64-bit `lea`

`S_memAlu` is the disjunction of the batch's form predicates (`doc/evidence/stageC-plan.md`,
section 2, B3), each proved as `InstrSimFor Enc.enc` for every register, hint and value:
* `XorMR64`: `xor [b + e], r64` (`REX.W 31 /r`, `Sim/Forms/MemAlu/XorMR.lean`);
* `XorRM64`: `xor r64, m`, `m` base+disp or base+index (`REX.W 33 /r`, `XorRM.lean`);
* `Lea64`: `lea r64, m`, `m` base+disp or base+index (`REX.W 8d /r`, `Lea.lean`).
The Boolean mirror `memAluB` is in `MemAlu/Classify.lean`, its soundness in `MemAlu/Sound.lean`.
-/

namespace KrakenRefinement.Sim.MemAlu

def S_memAlu (i : Instr) : Prop := XorMR64 i ∨ XorRM64 i ∨ Lea64 i

theorem instrSim_memAlu : InstrSimFor Enc.enc S_memAlu :=
  instrSim_or instrSim_xorMR64 (instrSim_or instrSim_xorRM64 instrSim_lea64)

end KrakenRefinement.Sim.MemAlu
