import KrakenRefinement.Sim.Forms.RmwAny32
import KrakenRefinement.Sim.Forms.RmwAny32.Classify

/-!
# Stage T5 (pass 2): soundness of `rmwAny32B`

`rmwAny32B_sound`: an instruction `rmwAny32B` accepts is in `S_rmwAny32`; one lemma per
sub-classifier (the proofs of `RmwAny/Sound.lean`, with the no-rip conjunct by `simp` on the
matched base).
-/

namespace KrakenRefinement.Sim.Rmw.Classify

open KrakenRefinement.Sim.Narrow

theorem rmwAluAny32B_sound {i : Instr} (h : rmwAluAny32B i = true) : S_rmwAluAny32 i := by
  unfold rmwAluAny32B at h
  split at h <;>
    first
    | exact ⟨(.add, _), .inl ⟨_, _, by simp, rfl⟩⟩ | exact ⟨(.or, _), .inl ⟨_, _, by simp, rfl⟩⟩
    | exact ⟨(.and, _), .inl ⟨_, _, by simp, rfl⟩⟩ | exact ⟨(.sub, _), .inl ⟨_, _, by simp, rfl⟩⟩
    | exact ⟨(.xor, _), .inl ⟨_, _, by simp, rfl⟩⟩ | exact ⟨(.cmp, _), .inl ⟨_, _, by simp, rfl⟩⟩
    | exact ⟨(.test, _), .inl ⟨_, _, by simp, rfl⟩⟩
    | exact ⟨(.add, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.or, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.and, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.sub, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.xor, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.cmp, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.test, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.add, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.or, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.and, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.sub, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.xor, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.cmp, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.test, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | cases h

theorem rmwCarryAny32B_sound {i : Instr} (h : rmwCarryAny32B i = true) : S_rmwCarryAny32 i := by
  unfold rmwCarryAny32B at h
  split at h <;>
    first
    | exact ⟨(.adc, _), .inl ⟨_, _, by simp, rfl⟩⟩ | exact ⟨(.sbb, _), .inl ⟨_, _, by simp, rfl⟩⟩
    | exact ⟨(.adc, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.sbb, _), .inr (.inl ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.adc, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | exact ⟨(.sbb, _), .inr (.inr ⟨_, _, by simp, rfl⟩)⟩
    | cases h

theorem rmwUnaryAny32B_sound {i : Instr} (h : rmwUnaryAny32B i = true) : S_rmwUnaryAny32 i := by
  unfold rmwUnaryAny32B at h
  split at h <;>
    first
    | exact ⟨(.inc, _), _, by simp, rfl⟩ | exact ⟨(.dec, _), _, by simp, rfl⟩
    | exact ⟨(.not, _), _, by simp, rfl⟩ | exact ⟨(.neg, _), _, by simp, rfl⟩
    | cases h

theorem rmwShiftAny32B_sound {i : Instr} (h : rmwShiftAny32B i = true) : S_rmwShiftAny32 i := by
  unfold rmwShiftAny32B at h
  split at h <;>
    first
    | exact ⟨(.rol, false), _, _, by simp, rfl⟩ | exact ⟨(.ror, false), _, _, by simp, rfl⟩
    | exact ⟨(.rcl, false), _, _, by simp, rfl⟩ | exact ⟨(.rcr, false), _, _, by simp, rfl⟩
    | exact ⟨(.shl, false), _, _, by simp, rfl⟩ | exact ⟨(.shr, false), _, _, by simp, rfl⟩
    | exact ⟨(.sar, false), _, _, by simp, rfl⟩
    | exact ⟨(.rol, true), _, _, by simp, rfl⟩ | exact ⟨(.ror, true), _, _, by simp, rfl⟩
    | exact ⟨(.rcl, true), _, _, by simp, rfl⟩ | exact ⟨(.rcr, true), _, _, by simp, rfl⟩
    | exact ⟨(.shl, true), _, _, by simp, rfl⟩ | exact ⟨(.shr, true), _, _, by simp, rfl⟩
    | exact ⟨(.sar, true), _, _, by simp, rfl⟩
    | cases h

theorem rmwShiftNAny32B_sound {i : Instr} (h : rmwShiftNAny32B i = true) : S_rmwShiftNAny32 i := by
  unfold rmwShiftNAny32B at h
  split at h <;>
    first
    | exact ⟨(.shl, false), _, _, by simp, rfl, trivial⟩
    | exact ⟨(.shr, false), _, _, by simp, rfl, trivial⟩
    | exact ⟨(.sar, false), _, _, by simp, rfl, trivial⟩
    | exact ⟨(.shl, true), _, _, by simp, rfl, trivial⟩
    | exact ⟨(.shr, true), _, _, by simp, rfl, trivial⟩
    | exact ⟨(.sar, true), _, _, by simp, rfl, trivial⟩
    | exact ⟨(.rol, false), _, _, by simp, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.ror, false), _, _, by simp, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcl, false), _, _, by simp, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcr, false), _, _, by simp, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rol, true), _, _, by simp, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.ror, true), _, _, by simp, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcl, true), _, _, by simp, rfl, _, rfl, of_decide_eq_true h⟩
    | exact ⟨(.rcr, true), _, _, by simp, rfl, _, rfl, of_decide_eq_true h⟩
    | cases h

theorem rmwShxdAny32B_sound {i : Instr} (h : rmwShxdAny32B i = true) : S_rmwShxdAny32 i := by
  unfold rmwShxdAny32B at h
  split at h <;>
    first
    | exact ⟨(true, false), _, _, _, by simp, rfl⟩ | exact ⟨(false, false), _, _, _, by simp, rfl⟩
    | exact ⟨(true, true), _, _, _, by simp, rfl⟩ | exact ⟨(false, true), _, _, _, by simp, rfl⟩
    | cases h

theorem rmwAny32B_sound {i : Instr} (h : rmwAny32B i = true) : S_rmwAny32 i := by
  simp only [rmwAny32B, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact .inl (rmwAluAny32B_sound h)
  · exact .inr (.inl (rmwCarryAny32B_sound h))
  · exact .inr (.inr (.inl (rmwUnaryAny32B_sound h)))
  · exact .inr (.inr (.inr (.inl (rmwShiftAny32B_sound h))))
  · exact .inr (.inr (.inr (.inr (.inl (rmwShiftNAny32B_sound h)))))
  · exact .inr (.inr (.inr (.inr (.inr (rmwShxdAny32B_sound h)))))

end KrakenRefinement.Sim.Rmw.Classify
