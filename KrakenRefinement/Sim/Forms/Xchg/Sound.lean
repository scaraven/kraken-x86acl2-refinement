import KrakenRefinement.Sim.Forms.Xchg
import KrakenRefinement.Sim.Forms.Xchg.Classify

/-!
# Stage T1 (`S_xchg`): soundness of the classifier

`xchgB_sound`: an instruction `xchgB` accepts is in `S_xchg`.
-/

namespace KrakenRefinement.Sim.Xchg.Classify

theorem xchgB_sound {i : Instr} (h : xchgB i = true) : S_xchg i := by
  unfold xchgB at h
  split at h <;>
    first
    | exact ⟨_, .inl ⟨_, _, _, rfl⟩⟩
    | exact ⟨_, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
    | exact ⟨_, .inr (.inr (.inr ⟨none, _, _, _, rfl⟩))⟩
    | exact ⟨_, .inr (.inr (.inr ⟨some _, _, _, _, rfl⟩))⟩
    | cases h

end KrakenRefinement.Sim.Xchg.Classify
