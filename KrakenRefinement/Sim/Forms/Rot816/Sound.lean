import KrakenRefinement.Sim.Forms.Rot816

/-!
# Stage E7 (`S_rot816`): soundness of the classifier

`rot816B_sound`: an instruction `rot816B` accepts is in `S_rot816`.
-/

namespace KrakenRefinement.Sim.Rot816.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses and the
count bound. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;>
    first | exact ⟨_, _, _, rfl, of_decide_eq_true $h:ident⟩ | simp at $h:ident))

theorem rot816B_sound {i : Instr} (h : rot816B i = true) : S_rot816 i := by
  simp only [rot816B, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h
  · refine .inl ?_
    classify_sound rolI8B h
  · iterate 1 refine .inr ?_
    refine .inl ?_
    classify_sound rorI8B h
  · iterate 2 refine .inr ?_
    refine .inl ?_
    classify_sound rclI8B h
  · iterate 3 refine .inr ?_
    refine .inl ?_
    classify_sound rcrI8B h
  · iterate 4 refine .inr ?_
    refine .inl ?_
    classify_sound rolI16B h
  · iterate 5 refine .inr ?_
    refine .inl ?_
    classify_sound rorI16B h
  · iterate 6 refine .inr ?_
    refine .inl ?_
    classify_sound rclI16B h
  · iterate 7 refine .inr ?_
    classify_sound rcrI16B h

end KrakenRefinement.Sim.Rot816.Classify
