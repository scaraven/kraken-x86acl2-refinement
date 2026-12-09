import KrakenRefinement.Sim.Forms.NarrowShift

/-!
# Stage S6 (`S_narrowShift`): soundness of the classifier

`narrowShiftB_sound`: an instruction `narrowShiftB` accepts is in `S_narrowShift`.
-/

namespace KrakenRefinement.Sim.NarrowShift.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;>
    first | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, rfl⟩ | simp at $h:ident))

theorem narrowShiftB_sound {i : Instr} (h : narrowShiftB i = true) : S_narrowShift i := by
  simp only [narrowShiftB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · refine .inl ?_
    classify_sound sarI8B h
  · iterate 1 refine .inr ?_
    refine .inl ?_
    classify_sound sarCL8B h
  · iterate 2 refine .inr ?_
    refine .inl ?_
    classify_sound shlCL8B h
  · iterate 3 refine .inr ?_
    refine .inl ?_
    classify_sound shrCL8B h
  · iterate 4 refine .inr ?_
    refine .inl ?_
    classify_sound sarI16B h
  · iterate 5 refine .inr ?_
    refine .inl ?_
    classify_sound sarCL16B h
  · iterate 6 refine .inr ?_
    refine .inl ?_
    classify_sound shlI16B h
  · iterate 7 refine .inr ?_
    refine .inl ?_
    classify_sound shlCL16B h
  · iterate 8 refine .inr ?_
    refine .inl ?_
    classify_sound shrI16B h
  · iterate 9 refine .inr ?_
    classify_sound shrCL16B h

end KrakenRefinement.Sim.NarrowShift.Classify
