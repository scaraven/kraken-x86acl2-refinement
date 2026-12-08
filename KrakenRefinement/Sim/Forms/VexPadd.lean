import KrakenRefinement.Sim.Forms.Vex.Padd

/-!
# Stage E13a batch `S_vexPadd`: `vpaddd` between registers

Group C of `doc/design/EXTEND-ABC.md` §1.5, C-3 register forms, under `Enc.encX`: `vpaddd` with
three xmm registers or three ymm registers (`VexPaddRR`, `Sim/Forms/Vex/Padd.lean`), both source
orders the encoder emits, `C5` and `C4` prefixes. The memory second source is not here.

`vexPaddB` is a Boolean classifier for the batch, sound for `S_vexPadd` (`vexPaddB_sound`).
-/

namespace KrakenRefinement.Sim.Vex

/-- The `vpaddd` register forms. -/
def S_vexPadd (i : Instr) : Prop := VexPaddRR i

theorem instrSim_vexPadd : InstrSimFor Enc.encX S_vexPadd := instrSim_vexPaddRR

/-- Classifier for `S_vexPadd`. -/
def vexPaddB : Instr → Bool
  | .avx _ .W128 (.vpaddd (.avx (.xmm _)) (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W256 (.vpaddd (.avx (.ymm _)) (.avx (.ymm _)) (.avx (.ymm _))) => true
  | _ => false

theorem vexPaddB_sound {i : Instr} (h : vexPaddB i = true) : S_vexPadd i := by
  unfold vexPaddB at h
  split at h
  · exact ⟨_, _, _, _, .inl rfl⟩
  · exact ⟨_, _, _, _, .inr rfl⟩
  · cases h

end KrakenRefinement.Sim.Vex
