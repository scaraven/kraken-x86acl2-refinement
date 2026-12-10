import KrakenRefinement.Sim.Forms.PushPop.M32

/-!
# Stage P1 (`S_p1a32`): `push [m]` and `pop [m]` at widths 64 and 16, address size 32

The address-size-32 variants of the memory cells of `S_p1` (`Sim/Forms/PushPop/Batch.lean`):
`push [m]` (`PushM64A32`, `PushM16A32`) and `pop [m]` (`PopM64A32`, `PopM16A32`) with a base
register (with or without an index) or no base. They are mode variants, not new §1.7 cells.
`instrSim_p1a32` is the one-step simulation. The batch enters `S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.PushPop

/-- The instructions of batch P1 at address size 32. -/
def S_p1a32 (i : Instr) : Prop :=
  PushM64A32 i ∨ PushM16A32 i ∨ PopM64A32 i ∨ PopM16A32 i

theorem instrSim_p1a32 : InstrSimFor Enc.enc S_p1a32 :=
  instrSim_or instrSim_pushM64A32 <| instrSim_or instrSim_pushM16A32 <|
    instrSim_or instrSim_popM64A32 instrSim_popM16A32

end KrakenRefinement.Sim.PushPop
