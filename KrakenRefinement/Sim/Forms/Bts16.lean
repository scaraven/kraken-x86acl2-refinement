import KrakenRefinement.Sim.Forms.Bts.Forms16

/-!
# Stage S3 (`Bts`): the batch `S_bts16` (`bts`, `btc` on a 16-bit register base)

The disjunction of the four 16-bit forms (`BtsRR16`, `BtsRI16`, `BtcRR16`, `BtcRI16`,
`Sim/Forms/Bts/Forms16.lean`) and `instrSim_bts16`, assembled with `instrSim_or`. The batch enters
`S_ext` through `S_A` (`KR/Ext/Set.lean`), after `S_bts`.
-/

namespace KrakenRefinement.Sim.Bts

/-- The 16-bit instructions of batch S3 (`Bts`). -/
def S_bts16 (i : Instr) : Prop := BtsRR16 i ∨ BtsRI16 i ∨ BtcRR16 i ∨ BtcRI16 i

theorem instrSim_bts16 : InstrSimFor Enc.enc S_bts16 :=
  instrSim_or instrSim_btsRR16 <| instrSim_or instrSim_btsRI16 <|
    instrSim_or instrSim_btcRR16 instrSim_btcRI16

end KrakenRefinement.Sim.Bts
