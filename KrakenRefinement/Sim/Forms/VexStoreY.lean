import KrakenRefinement.Sim.Forms.VexStoreY.Rows32

/-!
# Stage P4 (round 4): the batch `S_vexStoreY` (VEX.256 stores, issue I-7 fixed)

`vmovups`/`vmovdqu`/`vmovaps`/`vmovdqa [m], ymm` at address size 64 (any operand,
`VexMovStoreYAny`, `VexMovAStoreYAny`) and at address size 32 (a base register or none,
`VexMovStoreY32`, `VexMovAStoreY32`). Until stage P4 the model stored only the low 16 of the
32 bytes (issue I-7), so stages E15, S7 and T2 left these forms out (`Ext/VexI7.lean`,
`not_extX_vmova_out`). `instrSim_vexStoreY` is the one-step simulation under `Enc.encX`; the
batch enters `S_extX` through `S_C` (`KR/Ext/SetX.lean`).
-/

namespace KrakenRefinement.Sim.VexStoreY

/-- The VEX.256 stores to memory. -/
def S_vexStoreY (i : Instr) : Prop :=
  VexMovStoreYAny i ∨ VexMovAStoreYAny i ∨ VexMovStoreY32 i ∨ VexMovAStoreY32 i

theorem instrSim_vexStoreY : InstrSimFor Enc.encX S_vexStoreY :=
  instrSim_or instrSim_vexMovStoreYAny <|
    instrSim_or instrSim_vexMovAStoreYAny <|
    instrSim_or instrSim_vexMovStoreY32 instrSim_vexMovAStoreY32

end KrakenRefinement.Sim.VexStoreY
