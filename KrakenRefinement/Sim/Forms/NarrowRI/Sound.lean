import KrakenRefinement.Sim.Forms.NarrowRI
import KrakenRefinement.Sim.Forms.NarrowRI.Classify

/-!
# Stage E11 (`NarrowRI`): soundness of the classifier

`narrowRIB_sound`: an instruction `narrowRIB` accepts is in `S_narrowRI`.
-/

namespace KrakenRefinement.Sim.Narrow.Classify

theorem narrowRIB_sound {i : Instr} (h : narrowRIB i = true) : S_narrowRI i := by
  unfold narrowRIB at h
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

end KrakenRefinement.Sim.Narrow.Classify
