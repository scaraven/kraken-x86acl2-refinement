import KrakenRefinement.Sim.Forms.Shift2
import KrakenRefinement.Sim.Forms.Shift2.Classify

/-!
# Batch E3 (`S_shift2`): soundness of the classifier

`shift2B_sound`: an instruction `shift2B` accepts is in `S_shift2`.
-/

namespace KrakenRefinement.Sim.Shift2.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;>
    first | exact ⟨_, _, _, _, rfl⟩ | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, rfl⟩ | cases $h:ident))

theorem shift2B_sound {i : Instr} (h : shift2B i = true) : S_shift2 i := by
  simp only [shift2B, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h
  · refine .inl ?_
    classify_sound sarI64B h
  · iterate 1 refine .inr ?_
    refine .inl ?_
    classify_sound sarCL64B h
  · iterate 2 refine .inr ?_
    refine .inl ?_
    classify_sound rorI64B h
  · iterate 3 refine .inr ?_
    refine .inl ?_
    classify_sound rorCL64B h
  · iterate 4 refine .inr ?_
    refine .inl ?_
    classify_sound rolCL64B h
  · iterate 5 refine .inr ?_
    refine .inl ?_
    classify_sound shldI64B h
  · iterate 6 refine .inr ?_
    refine .inl ?_
    classify_sound shldCL64B h
  · iterate 7 refine .inr ?_
    refine .inl ?_
    classify_sound shrdI64B h
  · iterate 8 refine .inr ?_
    refine .inl ?_
    classify_sound sarI32B h
  · iterate 9 refine .inr ?_
    refine .inl ?_
    classify_sound sarCL32B h
  · iterate 10 refine .inr ?_
    refine .inl ?_
    classify_sound rorI32B h
  · iterate 11 refine .inr ?_
    refine .inl ?_
    classify_sound rorCL32B h
  · iterate 12 refine .inr ?_
    refine .inl ?_
    classify_sound rolCL32B h
  · iterate 13 refine .inr ?_
    refine .inl ?_
    classify_sound shlCL32B h
  · iterate 14 refine .inr ?_
    refine .inl ?_
    classify_sound shrCL32B h
  · iterate 15 refine .inr ?_
    refine .inl ?_
    classify_sound shldI32B h
  · iterate 16 refine .inr ?_
    refine .inl ?_
    classify_sound shldCL32B h
  · iterate 17 refine .inr ?_
    refine .inl ?_
    classify_sound shrdI32B h
  · iterate 18 refine .inr ?_
    refine .inl ?_
    classify_sound shrdCL32B h
  · iterate 19 refine .inr ?_
    refine .inl ?_
    classify_sound rclI64B h
  · iterate 20 refine .inr ?_
    refine .inl ?_
    classify_sound rclCL64B h
  · iterate 21 refine .inr ?_
    refine .inl ?_
    classify_sound rcrI64B h
  · iterate 22 refine .inr ?_
    refine .inl ?_
    classify_sound rcrCL64B h
  · iterate 23 refine .inr ?_
    refine .inl ?_
    classify_sound rclI32B h
  · iterate 24 refine .inr ?_
    refine .inl ?_
    classify_sound rclCL32B h
  · iterate 25 refine .inr ?_
    refine .inl ?_
    classify_sound rcrI32B h
  · iterate 26 refine .inr ?_
    classify_sound rcrCL32B h

end KrakenRefinement.Sim.Shift2.Classify
