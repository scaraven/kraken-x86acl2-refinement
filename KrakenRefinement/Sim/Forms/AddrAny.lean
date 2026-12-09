import KrakenRefinement.Sim.Forms.AddrAny.Mem64
import KrakenRefinement.Sim.Forms.AddrAny.Mov32Xor
import KrakenRefinement.Sim.Forms.AddrAny.MovStore
import KrakenRefinement.Sim.Forms.AddrAny.MovMI
import KrakenRefinement.Sim.Forms.AddrAny.Lea32
import KrakenRefinement.Sim.Forms.AddrAny.Movzx
import KrakenRefinement.Sim.Forms.AddrAny.Movx
import KrakenRefinement.Sim.Forms.AddrAny.Movsx
import KrakenRefinement.Sim.Forms.AddrAny.AluMI8
import KrakenRefinement.Sim.Forms.AddrAny.Cmov
import KrakenRefinement.Sim.Forms.AddrAny.Imul
import KrakenRefinement.Sim.Forms.AddrAny.ImulRmi
import KrakenRefinement.Sim.Forms.AddrAny.Mul
import KrakenRefinement.Sim.Forms.AddrAny.Jmp
import KrakenRefinement.Sim.Forms.AddrAny.Movsx32A
import KrakenRefinement.Sim.Forms.AddrAny.MemSrc32A
import KrakenRefinement.Sim.Forms.AddrAny.AluCarry32A
import KrakenRefinement.Sim.Forms.AddrAny.Misc32A
import KrakenRefinement.Sim.Forms.AddrAny.ImulRmi32A
import KrakenRefinement.Sim.Forms.AddrAny.B3Any32
import KrakenRefinement.Sim.Forms.AddrAny.S7Any32
import KrakenRefinement.Sim.Forms.AddrAny.ImmAny32
import KrakenRefinement.Sim.Forms.AddrAny.ImulRmiAny32

/-!
# Stage S7 (`AddrAny`): the batch `S_addrAny`

The disjunction of the 39 `…Any` forms of `Sim/Forms/AddrAny/` (the scalar memory forms of
earlier stages, each for every address-size-64 memory operand: `AddrExpr` with a base register,
`rip` or no base, any index, any displacement), of the 21 address-size-32 forms
`Movsx8M64A` … `Movsx16M32A` (`Sim/Forms/AddrAny/Movsx32A.lean`), `Movzx8M64A` … `Imul1M32A`
(`Sim/Forms/AddrAny/MemSrc32A.lean`), `AdcRM64A`, `SbbRM64A` (`AluCarry32A.lean`) and
`Movsxd64MA`, `JmpMemA`, `CallMemA` (`Misc32A.lean`), `ImulRMI64A`, `ImulRMI32A`
(`ImulRmi32A.lean`), base register with an optional index, and of the 39 address-size-32 forms
`…AAny` (stage S7 pass 4: `B3Any32.lean`, `S7Any32.lean`, `ImmAny32.lean`, `ImulRmiAny32.lean`),
every one of the 39 address-size-32 cells with a base register or none (absolute, index only); and
`instrSim_addrAny`, assembled with `instrSim_or`. The operands the encoder refuses (a `rip` base
with an index, an `rsp` index, any `rip` base at address size 32) satisfy the predicates and are
covered vacuously through `Encodable`, as the `rsp` index is in the `MemIx` forms. The batch
enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).

The twelve bit-count forms `TzcntRM64Any` … `BsrRM16Any` (`Sim/Forms/AddrAny/BitCount.lean`) are
proved but not in the batch: `Ext.not_extX_upstream_ops` (`KR/Ext/UpstreamOps.lean`) states that
no bit count with a rip-relative or base-less memory operand is in `S_extX`, and admitting them
would make that statement false (issue I-70).
-/

namespace KrakenRefinement.Sim.AddrAny

/-- The instructions of batch S7 (`AddrAny`). -/
def S_addrAny (i : Instr) : Prop :=
  MovLoad64Any i ∨
    MovStore64Any i ∨
    Lea64Any i ∨
    XorRM64Any i ∨
    AdcRM64Any i ∨
    SbbRM64Any i ∨
    MovLoad32Any i ∨
    MovStore32Any i ∨
    XorMR64Any i ∨
    MovStore8Any i ∨
    MovStore16Any i ∨
    MovMI64Any i ∨
    MovMI32Any i ∨
    MovMI16Any i ∨
    MovMI8Any i ∨
    Lea32Any i ∨
    Movzx8MAny i ∨
    Movzx16MAny i ∨
    Movsx8M32Any i ∨
    Movsx16M32Any i ∨
    Movzx8M64Any i ∨
    Movzx16M64Any i ∨
    Movsx8M64Any i ∨
    Movsx16M64Any i ∨
    Movsxd64MAny i ∨
    XorMI8Any i ∨
    CmpMI8Any i ∨
    CmovM64Any i ∨
    CmovM32Any i ∨
    ImulRM64Any i ∨
    ImulRM32Any i ∨
    ImulRMI64Any i ∨
    ImulRMI32Any i ∨
    MulM64Any i ∨
    MulM32Any i ∨
    Imul1M64Any i ∨
    Imul1M32Any i ∨
    JmpMemAny i ∨
    CallMemAny i ∨
    Movsx8M64A i ∨
    Movsx16M64A i ∨
    Movsx8M32A i ∨
    Movsx16M32A i ∨
    Movzx8M64A i ∨
    Movzx16M64A i ∨
    CmovM64A i ∨
    CmovM32A i ∨
    ImulRM64A i ∨
    ImulRM32A i ∨
    MulM64A i ∨
    MulM32A i ∨
    Imul1M64A i ∨
    Imul1M32A i ∨
    AdcRM64A i ∨
    SbbRM64A i ∨
    Movsxd64MA i ∨
    JmpMemA i ∨
    CallMemA i ∨
    ImulRMI64A i ∨
    ImulRMI32A i ∨
    MovLoad64AAny i ∨
    MovLoad32AAny i ∨
    MovStore64AAny i ∨
    MovStore32AAny i ∨
    MovStore16AAny i ∨
    MovStore8AAny i ∨
    Lea64AAny i ∨
    Lea32AAny i ∨
    XorRM64AAny i ∨
    XorMR64AAny i ∨
    Movzx8MAAny i ∨
    Movzx16MAAny i ∨
    Movsx8M64AAny i ∨
    Movsx16M64AAny i ∨
    Movsx8M32AAny i ∨
    Movsx16M32AAny i ∨
    Movzx8M64AAny i ∨
    Movzx16M64AAny i ∨
    CmovM64AAny i ∨
    CmovM32AAny i ∨
    ImulRM64AAny i ∨
    ImulRM32AAny i ∨
    MulM64AAny i ∨
    MulM32AAny i ∨
    Imul1M64AAny i ∨
    Imul1M32AAny i ∨
    AdcRM64AAny i ∨
    SbbRM64AAny i ∨
    Movsxd64MAAny i ∨
    JmpMemAAny i ∨
    CallMemAAny i ∨
    MovMI64AAny i ∨
    MovMI32AAny i ∨
    MovMI16AAny i ∨
    MovMI8AAny i ∨
    XorMI8AAny i ∨
    CmpMI8AAny i ∨
    ImulRMI64AAny i ∨
    ImulRMI32AAny i

theorem instrSim_addrAny : InstrSimFor Enc.enc S_addrAny :=
  instrSim_or instrSim_movLoad64Any <|
    instrSim_or instrSim_movStore64Any <|
    instrSim_or instrSim_lea64Any <|
    instrSim_or instrSim_xorRM64Any <|
    instrSim_or instrSim_adcRM64Any <|
    instrSim_or instrSim_sbbRM64Any <|
    instrSim_or instrSim_movLoad32Any <|
    instrSim_or instrSim_movStore32Any <|
    instrSim_or instrSim_xorMR64Any <|
    instrSim_or instrSim_movStore8Any <|
    instrSim_or instrSim_movStore16Any <|
    instrSim_or instrSim_movMI64Any <|
    instrSim_or instrSim_movMI32Any <|
    instrSim_or instrSim_movMI16Any <|
    instrSim_or instrSim_movMI8Any <|
    instrSim_or instrSim_lea32Any <|
    instrSim_or instrSim_movzx8MAny <|
    instrSim_or instrSim_movzx16MAny <|
    instrSim_or instrSim_movsx8M32Any <|
    instrSim_or instrSim_movsx16M32Any <|
    instrSim_or instrSim_movzx8M64Any <|
    instrSim_or instrSim_movzx16M64Any <|
    instrSim_or instrSim_movsx8M64Any <|
    instrSim_or instrSim_movsx16M64Any <|
    instrSim_or instrSim_movsxd64MAny <|
    instrSim_or instrSim_xorMI8Any <|
    instrSim_or instrSim_cmpMI8Any <|
    instrSim_or instrSim_cmovM64Any <|
    instrSim_or instrSim_cmovM32Any <|
    instrSim_or instrSim_imulRM64Any <|
    instrSim_or instrSim_imulRM32Any <|
    instrSim_or instrSim_imulRMI64Any <|
    instrSim_or instrSim_imulRMI32Any <|
    instrSim_or instrSim_mulM64Any <|
    instrSim_or instrSim_mulM32Any <|
    instrSim_or instrSim_imul1M64Any <|
    instrSim_or instrSim_imul1M32Any <|
    instrSim_or instrSim_jmpMemAny <|
    instrSim_or instrSim_callMemAny <|
    instrSim_or instrSim_movsx8M64A <|
    instrSim_or instrSim_movsx16M64A <|
    instrSim_or instrSim_movsx8M32A <|
    instrSim_or instrSim_movsx16M32A <|
    instrSim_or instrSim_movzx8M64A <|
    instrSim_or instrSim_movzx16M64A <|
    instrSim_or instrSim_cmovM64A <|
    instrSim_or instrSim_cmovM32A <|
    instrSim_or instrSim_imulRM64A <|
    instrSim_or instrSim_imulRM32A <|
    instrSim_or instrSim_mulM64A <|
    instrSim_or instrSim_mulM32A <|
    instrSim_or instrSim_imul1M64A <|
    instrSim_or instrSim_imul1M32A <|
    instrSim_or instrSim_adcRM64A <|
    instrSim_or instrSim_sbbRM64A <|
    instrSim_or instrSim_movsxd64MA <|
    instrSim_or instrSim_jmpMemA <|
    instrSim_or instrSim_callMemA <|
    instrSim_or instrSim_imulRMI64A <|
    instrSim_or instrSim_imulRMI32A <|
    instrSim_or instrSim_movLoad64AAny <|
    instrSim_or instrSim_movLoad32AAny <|
    instrSim_or instrSim_movStore64AAny <|
    instrSim_or instrSim_movStore32AAny <|
    instrSim_or instrSim_movStore16AAny <|
    instrSim_or instrSim_movStore8AAny <|
    instrSim_or instrSim_lea64AAny <|
    instrSim_or instrSim_lea32AAny <|
    instrSim_or instrSim_xorRM64AAny <|
    instrSim_or instrSim_xorMR64AAny <|
    instrSim_or instrSim_movzx8MAAny <|
    instrSim_or instrSim_movzx16MAAny <|
    instrSim_or instrSim_movsx8M64AAny <|
    instrSim_or instrSim_movsx16M64AAny <|
    instrSim_or instrSim_movsx8M32AAny <|
    instrSim_or instrSim_movsx16M32AAny <|
    instrSim_or instrSim_movzx8M64AAny <|
    instrSim_or instrSim_movzx16M64AAny <|
    instrSim_or instrSim_cmovM64AAny <|
    instrSim_or instrSim_cmovM32AAny <|
    instrSim_or instrSim_imulRM64AAny <|
    instrSim_or instrSim_imulRM32AAny <|
    instrSim_or instrSim_mulM64AAny <|
    instrSim_or instrSim_mulM32AAny <|
    instrSim_or instrSim_imul1M64AAny <|
    instrSim_or instrSim_imul1M32AAny <|
    instrSim_or instrSim_adcRM64AAny <|
    instrSim_or instrSim_sbbRM64AAny <|
    instrSim_or instrSim_movsxd64MAAny <|
    instrSim_or instrSim_jmpMemAAny <|
    instrSim_or instrSim_callMemAAny <|
    instrSim_or instrSim_movMI64AAny <|
    instrSim_or instrSim_movMI32AAny <|
    instrSim_or instrSim_movMI16AAny <|
    instrSim_or instrSim_movMI8AAny <|
    instrSim_or instrSim_xorMI8AAny <|
    instrSim_or instrSim_cmpMI8AAny <|
    instrSim_or instrSim_imulRMI64AAny <|
    instrSim_imulRMI32AAny

end KrakenRefinement.Sim.AddrAny
