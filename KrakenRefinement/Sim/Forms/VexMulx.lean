import KrakenRefinement.Sim.Forms.Vex.Mulx

/-!
# Stage E13a batch `S_mulx`: `mulx` with a register source

Group C of `doc/design/EXTEND-ABC.md` §1.5, C-4 register forms, under `Enc.encX`: `mulx hi, lo,
src` at 64 and 32 bits with register operands (`MulxRR`, `Sim/Forms/Vex/Mulx.lean`), every
register triple including `hi = lo`, both prefix hints (the encoder always emits `C4`, map `0F38`).
The memory source is not here.

`mulxB` is a Boolean classifier for the batch, sound for `S_mulx` (`mulxB_sound`).
-/

namespace KrakenRefinement.Sim.Vex

/-- The `mulx` register forms. -/
def S_mulx (i : Instr) : Prop := MulxRR i

theorem instrSim_mulx : InstrSimFor Enc.encX S_mulx := instrSim_mulxRR

/-- Classifier for `S_mulx`. -/
def mulxB : Instr → Bool
  | .regular _ .W64 (.mulx (.low _ .W64) (.low _ .W64) (.reg (.low _ .W64))) => true
  | .regular _ .W32 (.mulx (.low _ .W32) (.low _ .W32) (.reg (.low _ .W32))) => true
  | _ => false

theorem mulxB_sound {i : Instr} (h : mulxB i = true) : S_mulx i := by
  unfold mulxB at h
  split at h
  · exact .inl ⟨_, _, _, _, rfl⟩
  · exact .inr ⟨_, _, _, _, rfl⟩
  · cases h

end KrakenRefinement.Sim.Vex
