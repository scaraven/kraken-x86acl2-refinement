import KrakenRefinement.Sim.Forms.Rot816X

/-!
# Stage P4 (round 4, `S_rot816X`): soundness of the classifier

`rot816XB_sound`: an instruction `rot816XB` accepts is in `S_rot816X`.
-/

namespace KrakenRefinement.Sim.Rot816X.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;>
    first | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, rfl⟩ | simp at $h:ident))

theorem rot816XB_sound {i : Instr} (h : rot816XB i = true) : S_rot816X i := by
  simp only [rot816XB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · refine .inl ?_
    classify_sound rolI8XB h
  · iterate 1 refine .inr ?_
    refine .inl ?_
    classify_sound rolCL8B h
  · iterate 2 refine .inr ?_
    refine .inl ?_
    classify_sound rorI8XB h
  · iterate 3 refine .inr ?_
    refine .inl ?_
    classify_sound rorCL8B h
  · iterate 4 refine .inr ?_
    refine .inl ?_
    classify_sound rclI8XB h
  · iterate 5 refine .inr ?_
    refine .inl ?_
    classify_sound rclCL8B h
  · iterate 6 refine .inr ?_
    refine .inl ?_
    classify_sound rcrI8XB h
  · iterate 7 refine .inr ?_
    refine .inl ?_
    classify_sound rcrCL8B h
  · iterate 8 refine .inr ?_
    refine .inl ?_
    classify_sound rolI16XB h
  · iterate 9 refine .inr ?_
    refine .inl ?_
    classify_sound rolCL16B h
  · iterate 10 refine .inr ?_
    refine .inl ?_
    classify_sound rorI16XB h
  · iterate 11 refine .inr ?_
    refine .inl ?_
    classify_sound rorCL16B h
  · iterate 12 refine .inr ?_
    refine .inl ?_
    classify_sound rclI16XB h
  · iterate 13 refine .inr ?_
    refine .inl ?_
    classify_sound rclCL16B h
  · iterate 14 refine .inr ?_
    refine .inl ?_
    classify_sound rcrI16XB h
  · iterate 15 refine .inr ?_
    classify_sound rcrCL16B h

end KrakenRefinement.Sim.Rot816X.Classify
