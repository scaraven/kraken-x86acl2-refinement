import KrakenRefinement.Sim.Forms.Adx
import KrakenRefinement.Sim.Forms.Adx.Classify

/-!
# Stage P5 (round 4): soundness of `adxB`

`adxB_sound`: an instruction `adxB` accepts is in `S_adx`.
-/

namespace KrakenRefinement.Sim.Adx.Classify

theorem adxB_sound {i : Instr} (h : adxB i = true) : S_adx i := by
  unfold adxB at h
  split at h <;>
    first
    | exact .inl ⟨_, _, _, rfl⟩
    | exact .inr <| .inl ⟨_, _, _, rfl⟩
    | exact .inr <| .inr <| .inl ⟨_, _, _, rfl⟩
    | exact .inr <| .inr <| .inr <| .inl ⟨_, _, _, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| ⟨_, _, rfl⟩
    | cases h

end KrakenRefinement.Sim.Adx.Classify
