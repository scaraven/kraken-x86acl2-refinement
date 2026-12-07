import KrakenRefinement.Sim.Forms.NopAlign
import KrakenRefinement.Sim.Forms.NopAlign.Classify

/-!
# B6 `NopAlign`: soundness of the classifier
-/

namespace KrakenRefinement.Sim.NopAlign

theorem nopAlignB_sound {i : Instr} (h : nopAlignB i = true) : S_nopAlign i := by
  unfold nopAlignB at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

/-- The converse: the classifier accepts every instruction of `S_nopAlign`. -/
theorem nopAlignB_complete {i : Instr} (h : S_nopAlign i) : nopAlignB i = true := by
  obtain ⟨_, _, _, rfl⟩ := h; rfl

end KrakenRefinement.Sim.NopAlign
