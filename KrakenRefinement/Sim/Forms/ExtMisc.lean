import KrakenRefinement.Sim.Forms.ExtMisc.Movsx
import KrakenRefinement.Sim.Forms.ExtMisc.Df
import KrakenRefinement.Sim.Forms.ExtMisc.Nop
import KrakenRefinement.Sim.Forms.ExtMisc.Jmp
import KrakenRefinement.Sim.Forms.ExtMisc.Bswap

/-!
# Stage E4 (`ExtMisc`): the batch `S_extMisc` (EXTEND-ABC §1.1 A-6, A-7, A-9, A-10, A-11)

The disjunction of the batch's form predicates, each proved as `InstrSimFor Enc.enc` for every
register, base, index, displacement and hint, and `instrSim_extMisc`, assembled with
`instrSim_or`. The batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
* A-6 (`ExtMisc/Movsx.lean`): `Movsx8R32`, `Movsx16R32`, `Movsx8R64`, `Movsx16R64`,
  `Movsxd64R` (register sources, low byte/word/dword) and `Movsx8M64`, `Movsx16M64`,
  `Movsxd64M` (memory sources `[b + e]`, `[b + x*s + e]`);
* A-7 (`ExtMisc/Bswap.lean`): `Bswap64`, `Bswap32`;
* A-9 (`ExtMisc/Df.lean`): `Cld`, `Std`;
* A-10 (`ExtMisc/Nop.lean`): `NopN`;
* A-11 (`ExtMisc/Jmp.lean`): `JmpReg`, `JmpMem`, `CallMem` (the target's canonicity from
  Kraken's `CanonSucc`).
-/

namespace KrakenRefinement.Sim.ExtMisc

/-- The instructions of batch E4. -/
def S_extMisc (i : Instr) : Prop :=
  Movsx8R32 i ∨ Movsx16R32 i ∨ Movsx8R64 i ∨ Movsx16R64 i ∨ Movsxd64R i ∨ Movsx8M64 i ∨
    Movsx16M64 i ∨ Movsxd64M i ∨ Cld i ∨ Std i ∨ NopN i ∨ JmpReg i ∨ JmpMem i ∨
    CallMem i ∨ Bswap64 i ∨ Bswap32 i

theorem instrSim_extMisc : InstrSimFor Enc.enc S_extMisc :=
  instrSim_or instrSim_movsx8R32 <| instrSim_or instrSim_movsx16R32 <|
    instrSim_or instrSim_movsx8R64 <| instrSim_or instrSim_movsx16R64 <|
    instrSim_or instrSim_movsxd64R <| instrSim_or instrSim_movsx8M64 <|
    instrSim_or instrSim_movsx16M64 <| instrSim_or instrSim_movsxd64M <|
    instrSim_or instrSim_cld <| instrSim_or instrSim_std <| instrSim_or instrSim_nopN <|
    instrSim_or instrSim_jmpReg <| instrSim_or instrSim_jmpMem <| instrSim_or instrSim_callMem <|
    instrSim_or instrSim_bswap64 instrSim_bswap32

end KrakenRefinement.Sim.ExtMisc
