import KrakenRefinement.Sim.Forms.NarrowCarry
import KrakenRefinement.Sim.Forms.NarrowCarry.Classify

/-!
# Stage S6 (`S_narrowCarry`): soundness of the classifier

`narrowCarryB_sound`: an instruction `narrowCarryB` accepts is in `S_narrowCarry`.
-/

namespace KrakenRefinement.Sim.NarrowCarry.Classify

theorem narrowCarryB_sound {i : Instr} (h : narrowCarryB i = true) : S_narrowCarry i := by
  unfold narrowCarryB at h
  split at h <;>
    first
    | exact ⟨(.adc, .W8), .inl rfl, .inl ⟨_, _, _, rfl⟩⟩
    | exact ⟨(.sbb, .W8), .inl rfl, .inl ⟨_, _, _, rfl⟩⟩
    | exact ⟨(.adc, .W16), .inr rfl, .inl ⟨_, _, _, rfl⟩⟩
    | exact ⟨(.sbb, .W16), .inr rfl, .inl ⟨_, _, _, rfl⟩⟩
    | exact ⟨(.adc, .W8), .inl rfl, .inr ⟨_, _, _, rfl⟩⟩
    | exact ⟨(.sbb, .W8), .inl rfl, .inr ⟨_, _, _, rfl⟩⟩
    | exact ⟨(.adc, .W16), .inr rfl, .inr ⟨_, _, _, rfl⟩⟩
    | exact ⟨(.sbb, .W16), .inr rfl, .inr ⟨_, _, _, rfl⟩⟩
    | cases h

end KrakenRefinement.Sim.NarrowCarry.Classify
