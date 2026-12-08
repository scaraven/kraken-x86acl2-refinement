import KrakenRefinement.Sim.Forms.Bt.Forms

/-!
# Stage E11 (`Bt`): the batch `S_bt` (EXTEND-ABC §1.1 A-8, `bt` only)

The disjunction of the four `bt` forms: base `r64`/`r32`, offset a register of the same width or
an imm8 (`BtRR64` … `BtRI32`, `Sim/Forms/Bt/Forms.lean`), and `instrSim_bt`, the one-step
simulation for all of them, assembled with `instrSim_or`. `bts` is excluded (finding I-8). The
batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Bt

/-- The instructions of batch E11 (`Bt`). -/
def S_bt (i : Instr) : Prop :=
  BtRR64 i ∨ BtRR32 i ∨ BtRI64 i ∨ BtRI32 i

theorem instrSim_bt : InstrSimFor Enc.enc S_bt :=
  instrSim_or instrSim_btRR64 <| instrSim_or instrSim_btRR32 <|
    instrSim_or instrSim_btRI64 instrSim_btRI32

end KrakenRefinement.Sim.Bt
