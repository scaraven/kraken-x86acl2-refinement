import KrakenRefinement.Sim.Lib.Lib
import KrakenRefinement.Sim.Lib.Pop
import KrakenRefinement.Sim.Lib.RipRel
import KrakenRefinement.Sim.Lib.MovImm64

/-!
# `S_lib2`: `S_lib` and the forms of the Stage C1 library's second pass

`PopR` (pop, two-register post-state), `CmpRImm` (sign-extended imm8/imm32, group-1 dispatch),
`LeaRip` and `MovLoadRip` (rip-relative operand; GOT loads), `MovRImm64` (imm64 and imm32
sign-extended to 64). `lib2B` is the Boolean mirror, proved sound here.
-/

namespace KrakenRefinement.Sim

def S_lib2 (i : Instr) : Prop :=
  S_lib i ∨ PopR i ∨ CmpRImm i ∨ LeaRip i ∨ MovLoadRip i ∨ MovRImm64 i

theorem instrSim_lib2 : InstrSimFor Enc.enc S_lib2 :=
  instrSim_or instrSim_lib <| instrSim_or instrSim_popR <| instrSim_or instrSim_cmpRImm <|
    instrSim_or instrSim_leaRip <| instrSim_or instrSim_movLoadRip instrSim_movRImm64

namespace Classify

theorem lib2B_sound {i : Instr} (h : lib2B i = true) : S_lib2 i := by
  simp only [lib2B, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact .inl (libB_sound h)
  · refine .inr (.inl ?_)
    unfold popRB at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h
  · refine .inr (.inr (.inl ?_))
    unfold cmpRImmB at h; split at h <;> first | exact ⟨_, _, _, of_decide_eq_true h, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inl ?_)))
    unfold leaRipB at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    unfold movLoadRipB at h; split at h <;> first | exact ⟨_, _, rfl⟩ | cases h
  · refine .inr (.inr (.inr (.inr (.inr ?_))))
    unfold movRImm64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

end Classify

end KrakenRefinement.Sim
