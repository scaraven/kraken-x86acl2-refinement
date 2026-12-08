import KrakenRefinement.Sim.Forms.Rep.Sim

/-!
# Stage E6 (`String`): the batch `S_string` (EXTEND-ABC §3.1, B-1)

`movs` and `stos`, with and without `rep`, at widths 8, 16, 32 and 64 and address sizes 64 and
32: 32 forms. `instrSim_string` assembles `instrSim_movs` and `instrSim_stos` with `instrSim_or`.
The batch enters `S_ext` through `S_B` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Rep

/-- The instructions of batch E6. -/
def S_string (i : Instr) : Prop := Movs i ∨ Stos i

theorem instrSim_string : InstrSimFor Enc.enc S_string :=
  instrSim_or instrSim_movs instrSim_stos

end KrakenRefinement.Sim.Rep
