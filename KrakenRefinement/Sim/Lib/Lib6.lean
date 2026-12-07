import KrakenRefinement.Sim.Lib.Lib5
import KrakenRefinement.Sim.Lib.MovStore32

/-!
# `S_lib6`: `S_lib5` and the 4-byte store form of the Stage C1 library's fifth pass

`MovStore32` (4-byte memory store, `wr32` against `Mem.storeInt _ _ 4`, optional REX through
`memOperandAt`). `lib6B` is the Boolean mirror, proved sound here.
-/

namespace KrakenRefinement.Sim

def S_lib6 (i : Instr) : Prop := S_lib5 i ∨ MovStore32 i

theorem instrSim_lib6 : InstrSimFor Enc.enc S_lib6 :=
  instrSim_or instrSim_lib5 instrSim_movStore32

namespace Classify

theorem lib6B_sound {i : Instr} (h : lib6B i = true) : S_lib6 i := by
  simp only [lib6B, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (lib5B_sound h)
  · refine .inr ?_
    unfold movStore32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

end Classify

end KrakenRefinement.Sim
