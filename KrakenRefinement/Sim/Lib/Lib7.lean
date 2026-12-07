import KrakenRefinement.Sim.Lib.Lib6
import KrakenRefinement.Sim.Lib.AluRR64

/-!
# `S_lib7`: `S_lib6` and the 64-bit register-register `and`, `or`, `sub`

`AndRR`, `OrRR`, `SubRR` (`Sim/Lib/AluRR64.lean`), the users of the dispatch lemmas
`dispatch_21/23/09/0B/29/2B` and the spec runs `gpr_and_spec_8_run`, `gpr_or_spec_8_run`.
`lib7B` is the Boolean mirror, proved sound here.
-/

namespace KrakenRefinement.Sim

def S_lib7 (i : Instr) : Prop := S_lib6 i ∨ AndRR i ∨ OrRR i ∨ SubRR i

theorem instrSim_lib7 : InstrSimFor Enc.enc S_lib7 :=
  instrSim_or instrSim_lib6 <| instrSim_or instrSim_andRR <| instrSim_or instrSim_orRR
    instrSim_subRR

namespace Classify

theorem lib7B_sound {i : Instr} (h : lib7B i = true) : S_lib7 i := by
  simp only [lib7B, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact .inl (lib6B_sound h)
  · refine .inr (.inl ?_)
    unfold andRRB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inl ?_))
    unfold orRRB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr ?_))
    unfold subRRB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

end Classify

end KrakenRefinement.Sim
