import KrakenRefinement.Sim.Forms.NarrowMul
import KrakenRefinement.Sim.Forms.NarrowMul.Classify

/-!
# Stage S6 (`S_narrowMul`): soundness of the classifier

`narrowMulB_sound`: an instruction `narrowMulB` accepts is in `S_narrowMul`.
-/

namespace KrakenRefinement.Sim.NarrowMul.Classify

theorem narrowMulB_sound {i : Instr} (h : narrowMulB i = true) : S_narrowMul i := by
  unfold narrowMulB at h
  split at h <;>
    first
    | exact ⟨.mul, .inl ⟨_, _, rfl⟩⟩
    | exact ⟨.imul, .inl ⟨_, _, rfl⟩⟩
    | exact ⟨.mul, .inr ⟨_, _, rfl⟩⟩
    | exact ⟨.imul, .inr ⟨_, _, rfl⟩⟩
    | cases h

end KrakenRefinement.Sim.NarrowMul.Classify
