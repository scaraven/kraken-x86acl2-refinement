import KrakenRefinement.Sim.Forms.Bts.Forms

/-!
# Stage S3 (`Bts`): the batch `S_bts` (`bts`, `btc` on a register base)

The disjunction of the eight forms: `bts` or `btc`, base `r64`/`r32`, offset a register of the
same width or an imm8 (`BtsRR64` … `BtcRI32`, `Sim/Forms/Bts/Forms.lean`), and `instrSim_bts`,
the one-step simulation for all of them, assembled with `instrSim_or`. They became provable when
the vendored lean-sail moved to main (finding I-8 fixed upstream). The batch enters `S_ext`
through `S_A` (`KR/Ext/Set.lean`), next to `S_bt`.
-/

namespace KrakenRefinement.Sim.Bts

/-- The instructions of batch S3 (`Bts`). -/
def S_bts (i : Instr) : Prop :=
  BtsRR64 i ∨ BtsRR32 i ∨ BtsRI64 i ∨ BtsRI32 i ∨ BtcRR64 i ∨ BtcRR32 i ∨ BtcRI64 i ∨ BtcRI32 i

theorem instrSim_bts : InstrSimFor Enc.enc S_bts :=
  instrSim_or instrSim_btsRR64 <| instrSim_or instrSim_btsRR32 <|
    instrSim_or instrSim_btsRI64 <| instrSim_or instrSim_btsRI32 <|
    instrSim_or instrSim_btcRR64 <| instrSim_or instrSim_btcRR32 <|
    instrSim_or instrSim_btcRI64 instrSim_btcRI32

end KrakenRefinement.Sim.Bts
