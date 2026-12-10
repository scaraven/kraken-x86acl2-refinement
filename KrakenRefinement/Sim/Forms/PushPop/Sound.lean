import KrakenRefinement.Sim.Forms.PushPop.Batch
import KrakenRefinement.Sim.Forms.PushPop.Classify

/-!
# Stage P1 (`S_p1`): soundness of the classifier

`p1B_sound`: an instruction `p1B` accepts is in `S_p1`.
-/

namespace KrakenRefinement.Sim.PushPop.Classify

theorem p1B_sound {i : Instr} (h : p1B i = true) : S_p1 i := by
  unfold p1B at h
  split at h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))
  · cases h

end KrakenRefinement.Sim.PushPop.Classify
