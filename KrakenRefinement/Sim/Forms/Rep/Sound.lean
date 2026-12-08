import KrakenRefinement.Sim.Forms.Rep
import KrakenRefinement.Sim.Forms.Rep.Classify

/-!
# Stage E6 (`String`): soundness of the classifier

`stringB_sound`: an instruction `stringB` accepts is in `S_string`.
-/

namespace KrakenRefinement.Sim.Rep.Classify

theorem stringB_sound {i : Instr} (h : stringB i = true) : S_string i := by
  simp only [stringB, Bool.or_eq_true] at h
  rcases h with h | h
  · left
    unfold movsB at h
    split at h
    · exact ⟨_, _, _, Or.inl rfl, rfl⟩
    · exact ⟨_, _, _, Or.inr rfl, rfl⟩
    · cases h
  · right
    unfold stosB at h
    split at h
    · exact ⟨_, _, _, Or.inl rfl, rfl⟩
    · exact ⟨_, _, _, Or.inr rfl, rfl⟩
    · cases h

end KrakenRefinement.Sim.Rep.Classify
