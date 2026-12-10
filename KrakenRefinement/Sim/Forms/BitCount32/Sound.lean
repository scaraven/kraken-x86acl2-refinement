import KrakenRefinement.Sim.Forms.BitCount32
import KrakenRefinement.Sim.Forms.BitCount32.Classify

/-!
# Stage T5 (pass 3): soundness of `bitCountAny32B`

`bitCountAny32B_sound`: an instruction `bitCountAny32B` accepts is in `S_bitCountAny32` (the
no-rip conjunct by `simp` on the matched base).
-/

namespace KrakenRefinement.Sim.BitCount32.Classify

theorem bitCountAny32B_sound {i : Instr} (h : bitCountAny32B i = true) : S_bitCountAny32 i := by
  unfold bitCountAny32B at h
  split at h <;>
    first
    | exact .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
        .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
        .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
        .inl ⟨_, _, by simp, rfl⟩
    | exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
        ⟨_, _, by simp, rfl⟩
    | cases h

end KrakenRefinement.Sim.BitCount32.Classify
