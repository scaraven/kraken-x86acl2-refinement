import KrakenRefinement.Sim.Forms.PushPop.Batch32
import KrakenRefinement.Sim.Forms.PushPop.Classify32

/-!
# Stage P1 (`S_p1a32`): soundness of the classifier

`p1a32B_sound`: an instruction `p1a32B` accepts is in `S_p1a32`.
-/

namespace KrakenRefinement.Sim.PushPop.Classify

theorem p1a32B_sound {i : Instr} (h : p1a32B i = true) : S_p1a32 i := by
  unfold p1a32B at h
  split at h
  · exact .inl ⟨none, _, _, rfl⟩
  · exact .inl ⟨some _, _, _, rfl⟩
  · exact .inr (.inl ⟨none, _, _, rfl⟩)
  · exact .inr (.inl ⟨some _, _, _, rfl⟩)
  · exact .inr (.inr (.inl ⟨none, _, _, rfl⟩))
  · exact .inr (.inr (.inl ⟨some _, _, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨none, _, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨some _, _, _, rfl⟩))
  · cases h

end KrakenRefinement.Sim.PushPop.Classify
