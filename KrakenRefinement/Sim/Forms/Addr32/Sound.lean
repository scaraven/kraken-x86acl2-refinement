import KrakenRefinement.Sim.Forms.Addr32
import KrakenRefinement.Sim.Forms.Addr32.Classify

/-!
# Stage E5 (`Addr32`): soundness of the classifier

`addr32B_sound`: an instruction `addr32B` accepts is in `S_addr32`.
-/

namespace KrakenRefinement.Sim.Addr32.Classify

/-- One classifier against its predicate: the accepting pattern gives the witnesses. -/
local macro "classify_sound" f:ident h:ident : tactic => `(tactic| (
  unfold $f:ident at $h:ident
  split at $h:ident <;> first
    | exact ⟨_, _, _, _, rfl⟩
    | exact ⟨_, _, _, rfl⟩
    | exact ⟨_, _, _, (by simp), rfl⟩
    | cases $h:ident))

theorem addr32B_sound {i : Instr} (h : addr32B i = true) : S_addr32 i := by
  simp only [addr32B, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · unfold S_addr32
    left
    classify_sound lea64AB h
  · unfold S_addr32
    iterate 1 right
    left
    classify_sound lea32AB h
  · unfold S_addr32
    iterate 2 right
    left
    classify_sound movLoad64AB h
  · unfold S_addr32
    iterate 3 right
    left
    classify_sound movLoad32AB h
  · unfold S_addr32
    iterate 4 right
    left
    classify_sound movStore64AB h
  · unfold S_addr32
    iterate 5 right
    left
    classify_sound movStore32AB h
  · unfold S_addr32
    iterate 6 right
    left
    classify_sound movStore16AB h
  · unfold S_addr32
    iterate 7 right
    left
    classify_sound movStore8AB h
  · unfold S_addr32
    iterate 8 right
    left
    classify_sound movMI64AB h
  · unfold S_addr32
    iterate 9 right
    left
    classify_sound movMI32AB h
  · unfold S_addr32
    iterate 10 right
    left
    classify_sound movMI16AB h
  · unfold S_addr32
    iterate 11 right
    left
    classify_sound movMI8AB h
  · unfold S_addr32
    iterate 12 right
    left
    classify_sound movzx8MAB h
  · unfold S_addr32
    iterate 13 right
    left
    classify_sound movzx16MAB h
  · unfold S_addr32
    iterate 14 right
    left
    classify_sound xorMI8AB h
  · unfold S_addr32
    iterate 15 right
    left
    classify_sound cmpMI8AB h
  · unfold S_addr32
    iterate 16 right
    left
    classify_sound xorRM64AB h
  · unfold S_addr32
    iterate 17 right
    left
    classify_sound xorMR64AB h
  · unfold S_addr32
    iterate 18 right
    left
    classify_sound movzx8RAWB h
  · unfold S_addr32
    iterate 19 right
    left
    classify_sound movzx8HAWB h
  · unfold S_addr32
    iterate 20 right
    classify_sound movzx16RAWB h

end KrakenRefinement.Sim.Addr32.Classify
