import KrakenRefinement.Sim.Forms.Vex.Move

/-!
# Stage E12 (`S_vex`): the VEX forms of group C, as landed

Group C of `doc/design/EXTEND-ABC.md` §1.5, under `Enc.encX`. Landed: `vmovups` and `vmovdqu`
between xmm registers and between ymm registers (`VexMovRR`, the load and the store opcode of
each, `C5` and `C4` prefixes). The rest of group C is listed as not landed in EXTEND-ABC
"Stage E12 as landed".

`vexB` is a Boolean classifier for the batch, sound for `S_vex` (`vexB_sound`).
-/

namespace KrakenRefinement.Sim.Vex

/-- The VEX forms proved so far. -/
def S_vex (i : Instr) : Prop := VexMovRR i

theorem instrSim_vex : InstrSimFor Enc.encX S_vex := instrSim_vexMovRR

/-- Classifier for `S_vex`. -/
def vexB : Instr → Bool
  | .avx _ .W128 (.vmovups (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.vmovdqu (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W256 (.vmovups (.avx (.ymm _)) (.avx (.ymm _))) => true
  | .avx _ .W256 (.vmovdqu (.avx (.ymm _)) (.avx (.ymm _))) => true
  | _ => false

theorem vexB_sound {i : Instr} (h : vexB i = true) : S_vex i := by
  unfold vexB at h
  split at h
  · exact ⟨_, _, _, .inl rfl⟩
  · exact ⟨_, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, .inr (.inr (.inl rfl))⟩
  · exact ⟨_, _, _, .inr (.inr (.inr rfl))⟩
  · cases h

end KrakenRefinement.Sim.Vex
