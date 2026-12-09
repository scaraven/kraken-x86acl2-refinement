import KrakenRefinement.Sim.Forms.Vex.MoveMem

/-!
# Stage E15 batch `S_vexMem`: `vmovups`/`vmovdqu` with a memory operand

Group C of `doc/design/EXTEND-ABC.md` §1.5, the C-1 memory cells under `Enc.encX`: the loads
`xmm ← [m]` and `ymm ← [m]` (`VexMovLoad`) and the store `[m] ← xmm` (`VexMovStore`), with
`[m] = [b + e]` or `[b + x*s + e]` at address size 64 (`Sim/Forms/Vex/MoveMem.lean`). The ymm
stores are not here (I-7, `Ext/VexI7.lean`); nor are rip-relative or base-less operands and
address size 32.

`vexMemB` is a Boolean classifier for the batch, sound for `S_vexMem` (`vexMemB_sound`).
-/

namespace KrakenRefinement.Sim.Vex

/-- The VEX moves with a memory operand. -/
def S_vexMem (i : Instr) : Prop := VexMovLoad i ∨ VexMovStore i

theorem instrSim_vexMem : InstrSimFor Enc.encX S_vexMem :=
  instrSim_or instrSim_vexMovLoad instrSim_vexMovStore

/-- Classifier for `S_vexMem`. -/
def vexMemB : Instr → Bool
  | .avx .W64 .W128 (.vmovups (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W128 (.vmovdqu (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W256 (.vmovups (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W256 (.vmovdqu (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W128 (.vmovups (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.vmovdqu (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | _ => false

theorem vexMemB_sound {i : Instr} (h : vexMemB i = true) : S_vexMem i := by
  unfold vexMemB at h
  split at h
  · exact .inl ⟨_, _, _, _, .inl rfl⟩
  · exact .inl ⟨_, _, _, _, .inr (.inl rfl)⟩
  · exact .inl ⟨_, _, _, _, .inr (.inr (.inl rfl))⟩
  · exact .inl ⟨_, _, _, _, .inr (.inr (.inr rfl))⟩
  · exact .inr ⟨_, _, _, _, .inl rfl⟩
  · exact .inr ⟨_, _, _, _, .inr rfl⟩
  · cases h

end KrakenRefinement.Sim.Vex
