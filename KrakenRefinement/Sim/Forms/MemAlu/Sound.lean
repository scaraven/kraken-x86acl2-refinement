import KrakenRefinement.Sim.Forms.MemAlu
import KrakenRefinement.Sim.Forms.MemAlu.Classify

/-!
# B3 `MemAlu`: soundness of the classifier `memAluB`
-/

namespace KrakenRefinement.Sim.MemAlu

theorem memAluB_sound {i : Instr} (h : memAluB i = true) : S_memAlu i := by
  simp only [memAluB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · refine .inl ?_
    unfold xorMR64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · refine .inr (.inl ?_)
    unfold xorRM64B at h
    split at h
    · next ix _ =>
      cases ix with
      | none => exact .inl ⟨_, _, _, rfl⟩
      | some ix => exact .inr ⟨_, _, ix.reg, ix.scale, _, rfl⟩
    · cases h
  · refine .inr (.inr ?_)
    unfold lea64B at h
    split at h
    · next ix _ =>
      cases ix with
      | none => exact .inl ⟨_, _, _, rfl⟩
      | some ix => exact .inr ⟨_, _, ix.reg, ix.scale, _, rfl⟩
    · cases h

end KrakenRefinement.Sim.MemAlu
