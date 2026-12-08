import KrakenRefinement.Sim.Forms.AluCarry
import KrakenRefinement.Sim.Forms.AluCarry.Classify

/-!
# Batch `AluCarry`: soundness of the classifier `aluCarryB`
-/

namespace KrakenRefinement.Sim.AluCarry

theorem adcRR64B_sound {i : Instr} (h : adcRR64B i = true) : AdcRR64 i := by
  unfold adcRR64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem sbbRR64B_sound {i : Instr} (h : sbbRR64B i = true) : SbbRR64 i := by
  unfold sbbRR64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem adcRR32B_sound {i : Instr} (h : adcRR32B i = true) : AdcRR32 i := by
  unfold adcRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem sbbRR32B_sound {i : Instr} (h : sbbRR32B i = true) : SbbRR32 i := by
  unfold sbbRR32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem adcRI64B_sound {i : Instr} (h : adcRI64B i = true) : AdcRI64 i := by
  unfold adcRI64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem sbbRI64B_sound {i : Instr} (h : sbbRI64B i = true) : SbbRI64 i := by
  unfold sbbRI64B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem adcRI32B_sound {i : Instr} (h : adcRI32B i = true) : AdcRI32 i := by
  unfold adcRI32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem sbbRI32B_sound {i : Instr} (h : sbbRI32B i = true) : SbbRI32 i := by
  unfold sbbRI32B at h; split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

theorem adcRM64B_sound {i : Instr} (h : adcRM64B i = true) : AdcRM64 i := by
  unfold adcRM64B at h
  split at h
  · next ix _ =>
    cases ix with
    | none => exact .inl ⟨_, _, _, rfl⟩
    | some ix => exact .inr ⟨_, _, ix.reg, ix.scale, _, rfl⟩
  · cases h

theorem sbbRM64B_sound {i : Instr} (h : sbbRM64B i = true) : SbbRM64 i := by
  unfold sbbRM64B at h
  split at h
  · next ix _ =>
    cases ix with
    | none => exact .inl ⟨_, _, _, rfl⟩
    | some ix => exact .inr ⟨_, _, ix.reg, ix.scale, _, rfl⟩
  · cases h

/-- An instruction `aluCarryB` accepts is in `S_aluCarry`. -/
theorem aluCarryB_sound {i : Instr} (h : aluCarryB i = true) : S_aluCarry i := by
  simp only [aluCarryB, Bool.or_eq_true] at h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact .inl (adcRR64B_sound h)
  · exact .inr (.inl (sbbRR64B_sound h))
  · exact .inr (.inr (.inl (adcRR32B_sound h)))
  · exact .inr (.inr (.inr (.inl (sbbRR32B_sound h))))
  · exact .inr (.inr (.inr (.inr (.inl (adcRI64B_sound h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (sbbRI64B_sound h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (adcRI32B_sound h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (sbbRI32B_sound h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (adcRM64B_sound h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (sbbRM64B_sound h)))))))))

end KrakenRefinement.Sim.AluCarry
