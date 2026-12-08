import KrakenRefinement.Sim.Forms.Addr32.Lea

/-!
# Stage E5 (`Addr32`): the batch `S_addr32` (EXTEND-ABC §3.4, B-3)

The disjunction of the address-size-32 forms (the `67` prefix) and `instrSim_addr32`, the one-step
simulation for all of them, assembled with `instrSim_or`. The batch enters `S_ext` through `S_B`
(`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Addr32

/-- The instructions of batch E5. -/
def S_addr32 (i : Instr) : Prop :=
  Lea64A i ∨ Lea32A i

theorem instrSim_addr32 : InstrSimFor Enc.enc S_addr32 :=
  instrSim_or instrSim_lea64A instrSim_lea32A

end KrakenRefinement.Sim.Addr32
