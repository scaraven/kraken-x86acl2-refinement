import KrakenRefinement.Ext.SetX
import KrakenRefinement.HeadlineExt

/-!
# The headline under the extended encoder `Enc.encX` (EXTEND-ABC §2.2)

`headline_extX` is the refinement theorem for `S_extX` (`Ext/SetX.lean`): every `S_ext`
instruction, the legacy SSE forms (`S_sse`) and the VEX forms (`S_C`: `S_vex`, `S_vexPadd`,
`S_mulx`, `S_vexMem`), under `Enc.encX`, which encodes the vector instructions and is `Enc.enc`
elsewhere.

* `instrSim_extX_scalar`: the scalar simulation `instrSim_ext` carried to `Enc.encX` by
  `instrSim_transfer`, since no `S_ext` instruction is a VEX instruction (`ext_not_vex`);
* `instrSim_C`: group C, the disjunction of the landed VEX batches (the extension point);
* `headline_extX`, and the `Enc.enc` headlines for `S_ext`, `S_xmss3a20` and `S_xmss` derived from
  it by `refinementFor_enc_restrict` (programs without vector instructions encode identically).
-/

open KrakenRefinement.Sim KrakenRefinement.Ext
open KrakenRefinement.Programs3a20 (S_xmss3a20)

namespace KrakenRefinement

/-- The scalar forms under `Enc.encX`. -/
theorem instrSim_extX_scalar : InstrSimFor Enc.encX S_ext :=
  instrSim_transfer Enc.encExtX ext_not_vex instrSim_ext

/-- Every landed C batch is simulated. -/
theorem instrSim_C : InstrSimFor Enc.encX S_C := by
  delta S_C
  repeat' first
    | with_reducible apply instrSim_or
    | exact instrSim_empty _
    | exact Vex.instrSim_vex
    | exact Vex.instrSim_vexPadd
    | exact Vex.instrSim_mulx
    | exact Vex.instrSim_vexMem
    | exact Sim.MemSrc.instrSim_mulxMem
    | exact Sim.MemSrc.instrSim_vpadddMem
    | exact Vex.instrSim_bmi2
    | exact Sim.AddrAny.instrSim_addrAnyX
    | exact Sim.VexA.instrSim_vexA
    | exact Sim.AddrAny32X.instrSim_addrAny32X
    | exact Sim.VexStoreY.instrSim_vexStoreY

/-- Every `S_extX` form is simulated under `Enc.encX`. -/
theorem instrSim_extX : InstrSimFor Enc.encX S_extX :=
  instrSim_or instrSim_extX_scalar (instrSim_or Sse.instrSim_sse instrSim_C)

/-- Kraken's semantics refines the x86isa model on every program over `S_extX`, laid out with
the extended encoder `Enc.encX`. -/
theorem headline_extX : RefinementFor Enc.encX S_extX :=
  refinement_of_stepSim Enc.encX S_extX (stepSim_of_instrSim instrSim_extX)

/-- `headline_ext`'s statement, from `headline_extX`. -/
theorem headline_ext_of_extX : RefinementFor Enc.enc S_ext :=
  refinementFor_enc_restrict Enc.encExtX ext_not_vex ext_le_extX headline_extX

/-- `headline_990`'s statement, from `headline_extX`. -/
theorem headline_990_of_extX : RefinementFor Enc.enc S_xmss3a20 :=
  refinementFor_enc_restrict Enc.encExtX (fun i h => ext_not_vex i (xmss3a20_le_ext i h))
    (fun i h => ext_le_extX i (xmss3a20_le_ext i h)) headline_extX

/-- `headline`'s statement, from `headline_extX`. -/
theorem headline_of_extX : RefinementFor Enc.enc S_xmss :=
  refinementFor_enc_restrict Enc.encExtX
    (fun i h => ext_not_vex i (xmss3a20_le_ext i (Or.inl h)))
    (fun i h => ext_le_extX i (xmss3a20_le_ext i (Or.inl h))) headline_extX

end KrakenRefinement
