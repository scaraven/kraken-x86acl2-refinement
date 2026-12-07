import KrakenRefinement.Sim.Lib.Lib2
import KrakenRefinement.Sim.Lib.AluRR32

/-!
# `S_lib3`: `S_lib2` and the form of the Stage C1 library's third pass

`XorRR32` (ModRM decode with and without REX, operand size 4, zero-extending write, 32-bit
flags). `lib3B` is the Boolean mirror, proved sound here.
-/

namespace KrakenRefinement.Sim

def S_lib3 (i : Instr) : Prop := S_lib2 i ∨ XorRR32 i

theorem instrSim_lib3 : InstrSimFor Enc.enc S_lib3 :=
  instrSim_or instrSim_lib2 instrSim_xorRR32

namespace Classify

theorem lib3B_sound {i : Instr} (h : lib3B i = true) : S_lib3 i := by
  simp only [lib3B, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (lib2B_sound h)
  · refine .inr ?_
    unfold xorRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

end Classify

end KrakenRefinement.Sim
