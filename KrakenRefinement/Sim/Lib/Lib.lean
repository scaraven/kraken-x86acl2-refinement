import KrakenRefinement.Sim.Lib.AluRR
import KrakenRefinement.Sim.Lib.MovImm
import KrakenRefinement.Sim.Lib.Classify

/-!
# `S_lib`: the forms proved with the Stage C1 shared library

The representative forms that exercise the library (`doc/evidence/stageC-plan.md`): `XorRR`,
`CmpRR` (generic ALU decode, flag framework), `PushR` (REX/no-ModRM decode, stack store),
`MovRImm32` (imm32, 32-bit zero-extension). `libB` is their Boolean mirror, proved sound here.
-/

namespace KrakenRefinement.Sim

def S_lib (i : Instr) : Prop := XorRR i ∨ CmpRR i ∨ PushR i ∨ MovRImm32 i

theorem instrSim_lib : InstrSimFor Enc.enc S_lib :=
  instrSim_or instrSim_xorRR <| instrSim_or instrSim_cmpRR <|
    instrSim_or instrSim_pushR instrSim_movRImm32

namespace Classify

theorem libB_sound {i : Instr} (h : libB i = true) : S_lib i := by
  simp only [libB, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · refine .inl ?_
    unfold xorRRB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inl ?_)
    unfold cmpRRB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inr (.inl ?_))
    unfold pushRB at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr ?_))
    unfold movRImm32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

end Classify

end KrakenRefinement.Sim
