import KrakenRefinement.Sim.Forms.NarrowRI.RI
import KrakenRefinement.Sim.Forms.Narrow

/-!
# Stage E11 (`NarrowRI`): the batch `S_narrowRI` (EXTEND-ABC §1.2 A-12, register-immediate)

`NarrowRI o w`: `op r, imm` for `op` in `add or and sub xor cmp test` (`BOp`) at `w` = 8
(`al`..`r15b` and `ah ch dh bh`) or 16 (`ax`..`r15w`), 14 forms, every immediate the encoder
accepts, the accumulator short encodings included. `instrSim_narrowRI` is the one-step simulation.
The batch enters `S_ext` through `S_A` (`KR/Ext/Set.lean`).
-/

namespace KrakenRefinement.Sim.Narrow

/-- The instructions of batch E11 (`NarrowRI`). -/
def S_narrowRI (i : Instr) : Prop :=
  ∃ (p : BOp × Width), Narrow p.2 ∧ NarrowRI p.1 p.2 i

theorem instrSim_narrowRI : InstrSimFor Enc.enc S_narrowRI := by
  refine instrSim_exists fun p => ?_
  intro _ _ hints k i s σ Q hk hS
  exact instrSim_ri p.1 hS.1 hints k i s σ Q hk hS.2

end KrakenRefinement.Sim.Narrow
