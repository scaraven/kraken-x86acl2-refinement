import KrakenRefinement.Sim.Forms.Vex.Shx
import KrakenRefinement.Sim.Forms.Vex.Rorx

/-!
# Stage S1 batch `S_bmi2`: BMI2 shifts and rotate with a register source

Group C of `doc/design/EXTEND-ABC.md` §1.5, under `Enc.encX`: `shlx`, `sarx`, `shrx d, src, cnt`
at 64 and 32 bits with register operands (`ShlxRR64` … `ShrxRR32`, `Sim/Forms/Vex/Shx.lean`),
every register triple, every address size and hint (the encoder always emits `C4`, map `0F38`),
and `rorx d, src, imm` at 64 and 32 bits with register operands (`RorxRR64`, `RorxRR32`,
`Sim/Forms/Vex/Rorx.lean`; map `0F3A`), every immediate expression the encoder admits. The memory
source is not here.

`bmi2B` is a Boolean classifier for the batch, sound for `S_bmi2` (`bmi2B_sound`).
-/

namespace KrakenRefinement.Sim.Vex

/-- The BMI2 register forms of stage S1. -/
def S_bmi2 (i : Instr) : Prop :=
  ShlxRR64 i ∨ SarxRR64 i ∨ ShrxRR64 i ∨ ShlxRR32 i ∨ SarxRR32 i ∨ ShrxRR32 i ∨
    RorxRR64 i ∨ RorxRR32 i

theorem instrSim_bmi2 : InstrSimFor Enc.encX S_bmi2 :=
  instrSim_or instrSim_shlxRR64 <| instrSim_or instrSim_sarxRR64 <|
    instrSim_or instrSim_shrxRR64 <| instrSim_or instrSim_shlxRR32 <|
    instrSim_or instrSim_sarxRR32 <| instrSim_or instrSim_shrxRR32 <|
    instrSim_or instrSim_rorxRR64 instrSim_rorxRR32

/-- Classifier for `S_bmi2`. -/
def bmi2B : Instr → Bool
  | .regular _ .W64 (.shlx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64)) => true
  | .regular _ .W64 (.sarx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64)) => true
  | .regular _ .W64 (.shrx (.low _ .W64) (.reg (.low _ .W64)) (.low _ .W64)) => true
  | .regular _ .W32 (.shlx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32)) => true
  | .regular _ .W32 (.sarx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32)) => true
  | .regular _ .W32 (.shrx (.low _ .W32) (.reg (.low _ .W32)) (.low _ .W32)) => true
  | .regular _ .W64 (.rorx (.low _ .W64) (.reg (.low _ .W64)) _) => true
  | .regular _ .W32 (.rorx (.low _ .W32) (.reg (.low _ .W32)) _) => true
  | _ => false

theorem bmi2B_sound {i : Instr} (h : bmi2B i = true) : S_bmi2 i := by
  unfold bmi2B at h
  split at h
  · exact .inl ⟨_, _, _, _, rfl⟩
  · exact .inr <| .inl ⟨_, _, _, _, rfl⟩
  · exact .inr <| .inr <| .inl ⟨_, _, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inl ⟨_, _, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨_, _, _, _, rfl⟩
  · cases h

end KrakenRefinement.Sim.Vex
