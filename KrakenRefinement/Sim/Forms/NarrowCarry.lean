import KrakenRefinement.Sim.Forms.NarrowCarry.RI
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage S6 (`S_narrowCarry`): `adc`/`sbb` at widths 8 and 16

The eight carry cells of EXTEND-ABC §1.7's narrow residue: `adc` and `sbb` at `w` = 8 (`al`..`r15b`
and `ah ch dh bh`) or 16 (`ax`..`r15w`), `r, r` (`NarrowCRR`) and `r, imm` (`NarrowCRI`, every
immediate the encoder accepts, the accumulator and `83` short encodings included).
`instrSim_narrowCarry` is the one-step simulation. The batch enters `S_ext` through `S_A`.
-/

namespace KrakenRefinement.Sim.NarrowCarry

open KrakenRefinement.Sim.Narrow

/-- The instructions of batch S6 (narrow `adc`/`sbb`). -/
def S_narrowCarry (i : Instr) : Prop :=
  ∃ (p : COp × Width), Narrow p.2 ∧ (NarrowCRR p.1 p.2 i ∨ NarrowCRI p.1 p.2 i)

theorem instrSim_narrowCarry : InstrSimFor Enc.enc S_narrowCarry := by
  refine instrSim_exists fun p => ?_
  intro _ _ hints k i s σ Q hk hS
  exact instrSim_or (instrSim_crr p.1 hS.1) (instrSim_cri p.1 hS.1) hints k i s σ Q hk hS.2

end KrakenRefinement.Sim.NarrowCarry
