import KrakenRefinement.Sim.Lib.Lib4
import KrakenRefinement.Sim.Lib.MovLoad32

/-!
# `S_lib5`: `S_lib4` and the form of the Stage C1 library's fifth pass

`MovLoad32` (4-byte memory load, optional REX, generic memory operand `memOperandAt`). `lib5B` is
the Boolean mirror, proved sound here.
-/

namespace KrakenRefinement.Sim

def S_lib5 (i : Instr) : Prop := S_lib4 i ∨ MovLoad32 i

theorem instrSim_lib5 : InstrSimFor Enc.enc S_lib5 :=
  instrSim_or instrSim_lib4 instrSim_movLoad32

namespace Classify

theorem lib5B_sound {i : Instr} (h : lib5B i = true) : S_lib5 i := by
  simp only [lib5B, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (lib4B_sound h)
  · refine .inr ?_
    unfold movLoad32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

end Classify

end KrakenRefinement.Sim
