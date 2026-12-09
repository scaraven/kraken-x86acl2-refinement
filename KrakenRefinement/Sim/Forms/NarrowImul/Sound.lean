import KrakenRefinement.Sim.Forms.NarrowImul
import KrakenRefinement.Sim.Forms.NarrowImul.Classify

/-!
# Stage S6 (`S_narrowImul`): soundness of the classifier

`narrowImulB_sound`: an instruction `narrowImulB` accepts is in `S_narrowImul`.
-/

namespace KrakenRefinement.Sim.NarrowImul.Classify

theorem narrowImulB_sound {i : Instr} (h : narrowImulB i = true) : S_narrowImul i := by
  unfold narrowImulB at h
  split at h
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, _, _, _, .inl rfl, rfl⟩
  · exact .inr ⟨_, _, _, _, _, .inr ⟨rfl, rfl⟩, rfl⟩
  · cases h

end KrakenRefinement.Sim.NarrowImul.Classify
