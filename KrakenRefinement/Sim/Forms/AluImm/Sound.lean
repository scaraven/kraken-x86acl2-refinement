import KrakenRefinement.Sim.Forms.AluImm
import KrakenRefinement.Sim.Forms.AluImm.Classify

/-!
# Batch B2 (`AluImm`): soundness of the classifier

`aluImmB_sound`: an instruction `aluImmB` accepts is in `S_aluImm`.
-/

namespace KrakenRefinement.Sim.AluImm.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;> first | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, rfl⟩ | cases $h:ident))

theorem aluImmB_sound {i : Instr} (h : aluImmB i = true) : S_aluImm i := by
  simp only [aluImmB, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h
  · refine .inl ?_
    classify_sound addRI64B h
  · iterate 1 refine .inr ?_
    refine .inl ?_
    classify_sound subRI64B h
  · iterate 2 refine .inr ?_
    refine .inl ?_
    classify_sound andRI64B h
  · iterate 3 refine .inr ?_
    refine .inl ?_
    classify_sound cmpRaxImmB h
  · iterate 4 refine .inr ?_
    refine .inl ?_
    classify_sound not64B h
  · iterate 5 refine .inr ?_
    refine .inl ?_
    classify_sound inc64B h
  · iterate 6 refine .inr ?_
    refine .inl ?_
    classify_sound rolI64B h
  · iterate 7 refine .inr ?_
    refine .inl ?_
    classify_sound shlI64B h
  · iterate 8 refine .inr ?_
    refine .inl ?_
    classify_sound shrI64B h
  · iterate 9 refine .inr ?_
    refine .inl ?_
    classify_sound shlCL64B h
  · iterate 10 refine .inr ?_
    refine .inl ?_
    classify_sound shrCL64B h
  · iterate 11 refine .inr ?_
    refine .inl ?_
    classify_sound cmpRI32B h
  · iterate 12 refine .inr ?_
    refine .inl ?_
    classify_sound orRI32B h
  · iterate 13 refine .inr ?_
    refine .inl ?_
    classify_sound testRI8B h
  · iterate 14 refine .inr ?_
    refine .inl ?_
    classify_sound andRI8B h
  · iterate 15 refine .inr ?_
    refine .inl ?_
    classify_sound inc8B h
  · iterate 16 refine .inr ?_
    refine .inl ?_
    classify_sound rolI32B h
  · iterate 17 refine .inr ?_
    refine .inl ?_
    classify_sound shlI32B h
  · iterate 18 refine .inr ?_
    refine .inl ?_
    classify_sound shrI32B h
  · iterate 19 refine .inr ?_
    refine .inl ?_
    classify_sound shlI8B h
  · iterate 20 refine .inr ?_
    refine .inl ?_
    classify_sound shrI8B h
  · iterate 21 refine .inr ?_
    classify_sound shrd64B h

end KrakenRefinement.Sim.AluImm.Classify
