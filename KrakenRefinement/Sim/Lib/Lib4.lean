import KrakenRefinement.Sim.Lib.Lib3
import KrakenRefinement.Sim.Lib.Setcc

/-!
# `S_lib4`: `S_lib3` and the form of the Stage C1 library's fourth pass

`SetccR` (8-bit register merge, two-byte opcode with ModRM, condition codes). `lib4B` is the
Boolean mirror, proved sound here.
-/

namespace KrakenRefinement.Sim

def S_lib4 (i : Instr) : Prop := S_lib3 i ∨ SetccR i

theorem instrSim_lib4 : InstrSimFor Enc.enc S_lib4 :=
  instrSim_or instrSim_lib3 instrSim_setccR

namespace Classify

theorem lib4B_sound {i : Instr} (h : lib4B i = true) : S_lib4 i := by
  simp only [lib4B, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (lib3B_sound h)
  · refine .inr ?_
    unfold setccRB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

end Classify

end KrakenRefinement.Sim
