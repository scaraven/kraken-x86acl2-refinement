import KrakenRefinement.Sim.Forms.Narrow
import KrakenRefinement.Sim.Forms.Narrow.Classify

/-!
# Stage E8 (`Narrow`): soundness of the classifier

`narrowB_sound`: an instruction `narrowB` accepts is in `S_narrow`.
-/

namespace KrakenRefinement.Sim.Narrow.Classify

theorem rrB_sound {i : Instr} (h : rrB i = true) :
    ∃ (p : BOp × Width), Narrow p.2 ∧ NarrowRR p.1 p.2 i := by
  unfold rrB at h
  split at h <;>
    first
    | exact ⟨(.add, .W8), .inl rfl, _, _, _, rfl⟩ | exact ⟨(.or, .W8), .inl rfl, _, _, _, rfl⟩
    | exact ⟨(.and, .W8), .inl rfl, _, _, _, rfl⟩ | exact ⟨(.sub, .W8), .inl rfl, _, _, _, rfl⟩
    | exact ⟨(.xor, .W8), .inl rfl, _, _, _, rfl⟩ | exact ⟨(.cmp, .W8), .inl rfl, _, _, _, rfl⟩
    | exact ⟨(.test, .W8), .inl rfl, _, _, _, rfl⟩
    | exact ⟨(.add, .W16), .inr rfl, _, _, _, rfl⟩ | exact ⟨(.or, .W16), .inr rfl, _, _, _, rfl⟩
    | exact ⟨(.and, .W16), .inr rfl, _, _, _, rfl⟩ | exact ⟨(.sub, .W16), .inr rfl, _, _, _, rfl⟩
    | exact ⟨(.xor, .W16), .inr rfl, _, _, _, rfl⟩ | exact ⟨(.cmp, .W16), .inr rfl, _, _, _, rfl⟩
    | exact ⟨(.test, .W16), .inr rfl, _, _, _, rfl⟩
    | cases h

theorem unB_sound {i : Instr} (h : unB i = true) :
    ∃ (p : UOp × Width), Narrow p.2 ∧ NarrowUn p.1 p.2 i := by
  unfold unB at h
  split at h <;>
    first
    | exact ⟨(.inc, .W8), .inl rfl, _, _, rfl⟩ | exact ⟨(.dec, .W8), .inl rfl, _, _, rfl⟩
    | exact ⟨(.not, .W8), .inl rfl, _, _, rfl⟩ | exact ⟨(.neg, .W8), .inl rfl, _, _, rfl⟩
    | exact ⟨(.inc, .W16), .inr rfl, _, _, rfl⟩ | exact ⟨(.dec, .W16), .inr rfl, _, _, rfl⟩
    | exact ⟨(.not, .W16), .inr rfl, _, _, rfl⟩ | exact ⟨(.neg, .W16), .inr rfl, _, _, rfl⟩
    | cases h

theorem narrowB_sound {i : Instr} (h : narrowB i = true) : S_narrow i := by
  simp only [narrowB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (rrB_sound h)
  · exact .inr (unB_sound h)

end KrakenRefinement.Sim.Narrow.Classify
