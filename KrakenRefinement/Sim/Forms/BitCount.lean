import KrakenRefinement.Sim.Forms.BitCount.Forms
import KrakenRefinement.Sim.Forms.BitCount.Forms16
import KrakenRefinement.Sim.Forms.BitCount.MemForms

/-!
# Stage S1 (`BitCount`): the batch `S_bitCount`

The disjunction of the twelve register forms of `tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64 and
32 bits (`TzcntRR64` … `BsrRR32`, `Sim/Forms/BitCount/Forms.lean`) and at 16 bits (`TzcntRR16` …
`BsrRR16`, `Sim/Forms/BitCount/Forms16.lean`), the twelve memory-source forms at 64, 32 and 16
bits (`TzcntRM64` … `BsrRM16`, `Sim/Forms/BitCount/MemForms.lean`), and `instrSim_bitCount`,
assembled with `instrSim_or`. The batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.BitCount

/-- The instructions of batch S1 (`BitCount`). -/
def S_bitCount (i : Instr) : Prop :=
  TzcntRR64 i ∨ TzcntRR32 i ∨ LzcntRR64 i ∨ LzcntRR32 i ∨ PopcntRR64 i ∨ PopcntRR32 i ∨
    BsrRR64 i ∨ BsrRR32 i ∨ TzcntRR16 i ∨ LzcntRR16 i ∨ PopcntRR16 i ∨ BsrRR16 i ∨
    TzcntRM64 i ∨ LzcntRM64 i ∨ PopcntRM64 i ∨ BsrRM64 i ∨ TzcntRM32 i ∨ LzcntRM32 i ∨
    PopcntRM32 i ∨ BsrRM32 i ∨ TzcntRM16 i ∨ LzcntRM16 i ∨ PopcntRM16 i ∨ BsrRM16 i

theorem instrSim_bitCount : InstrSimFor Enc.enc S_bitCount :=
  instrSim_or instrSim_tzcntRR64 <| instrSim_or instrSim_tzcntRR32 <|
    instrSim_or instrSim_lzcntRR64 <| instrSim_or instrSim_lzcntRR32 <|
    instrSim_or instrSim_popcntRR64 <| instrSim_or instrSim_popcntRR32 <|
    instrSim_or instrSim_bsrRR64 <| instrSim_or instrSim_bsrRR32 <|
    instrSim_or instrSim_tzcntRR16 <| instrSim_or instrSim_lzcntRR16 <|
    instrSim_or instrSim_popcntRR16 <| instrSim_or instrSim_bsrRR16 <|
    instrSim_or instrSim_tzcntRM64 <|
    instrSim_or instrSim_lzcntRM64 <|
    instrSim_or instrSim_popcntRM64 <|
    instrSim_or instrSim_bsrRM64 <|
    instrSim_or instrSim_tzcntRM32 <|
    instrSim_or instrSim_lzcntRM32 <|
    instrSim_or instrSim_popcntRM32 <|
    instrSim_or instrSim_bsrRM32 <|
    instrSim_or instrSim_tzcntRM16 <|
    instrSim_or instrSim_lzcntRM16 <|
    instrSim_or instrSim_popcntRM16 <|
    instrSim_bsrRM16

end KrakenRefinement.Sim.BitCount
