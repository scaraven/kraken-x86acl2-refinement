import KrakenRefinement.Sim.Forms.BitCount.Forms
import KrakenRefinement.Sim.Forms.BitCount.Forms16

/-!
# Stage S1 (`BitCount`): the batch `S_bitCount`

The disjunction of the twelve register forms of `tzcnt`, `lzcnt`, `popcnt` and `bsr` at 64 and
32 bits (`TzcntRR64` … `BsrRR32`, `Sim/Forms/BitCount/Forms.lean`) and at 16 bits (`TzcntRR16` …
`BsrRR16`, `Sim/Forms/BitCount/Forms16.lean`), and `instrSim_bitCount`,
assembled with `instrSim_or`. The batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.BitCount

/-- The instructions of batch S1 (`BitCount`). -/
def S_bitCount (i : Instr) : Prop :=
  TzcntRR64 i ∨ TzcntRR32 i ∨ LzcntRR64 i ∨ LzcntRR32 i ∨ PopcntRR64 i ∨ PopcntRR32 i ∨
    BsrRR64 i ∨ BsrRR32 i ∨ TzcntRR16 i ∨ LzcntRR16 i ∨ PopcntRR16 i ∨ BsrRR16 i

theorem instrSim_bitCount : InstrSimFor Enc.enc S_bitCount :=
  instrSim_or instrSim_tzcntRR64 <| instrSim_or instrSim_tzcntRR32 <|
    instrSim_or instrSim_lzcntRR64 <| instrSim_or instrSim_lzcntRR32 <|
    instrSim_or instrSim_popcntRR64 <| instrSim_or instrSim_popcntRR32 <|
    instrSim_or instrSim_bsrRR64 <| instrSim_or instrSim_bsrRR32 <|
    instrSim_or instrSim_tzcntRR16 <| instrSim_or instrSim_lzcntRR16 <|
    instrSim_or instrSim_popcntRR16 instrSim_bsrRR16

end KrakenRefinement.Sim.BitCount
