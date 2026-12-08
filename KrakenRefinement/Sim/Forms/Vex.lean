import KrakenRefinement.Sim.Forms.Vex.Move
import KrakenRefinement.Sim.Forms.Vex.Zero

/-!
# Stage E12 (`S_vex`): the VEX forms of group C, as landed

Group C of `doc/design/EXTEND-ABC.md` §1.5, under `Enc.encX`. Landed: `vmovups` and `vmovdqu`
between xmm registers and between ymm registers (`VexMovRR`, the load and the store opcode of
each, `C5` and `C4` prefixes) and `vzeroupper` (`VZeroUpper`). The rest of group C is listed as not landed in EXTEND-ABC
"Stage E12 as landed".

`vexB` is a Boolean classifier for the batch, sound for `S_vex` (`vexB_sound`).
-/

namespace KrakenRefinement.Sim.Vex

/-- The VEX forms proved so far. -/
def S_vex (i : Instr) : Prop := VexMovRR i ∨ VZeroUpper i

theorem instrSim_vex : InstrSimFor Enc.encX S_vex :=
  instrSim_or instrSim_vexMovRR instrSim_vzeroupper

/-- Classifier for `S_vex`. -/
def vexB : Instr → Bool
  | .avx _ .W128 (.vmovups (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.vmovdqu (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W256 (.vmovups (.avx (.ymm _)) (.avx (.ymm _))) => true
  | .avx _ .W256 (.vmovdqu (.avx (.ymm _)) (.avx (.ymm _))) => true
  | .avx _ _ .vzeroupper => true
  | _ => false

theorem vexB_sound {i : Instr} (h : vexB i = true) : S_vex i := by
  unfold vexB at h
  split at h
  · exact .inl ⟨_, _, _, .inl rfl⟩
  · exact .inl ⟨_, _, _, .inr (.inl rfl)⟩
  · exact .inl ⟨_, _, _, .inr (.inr (.inl rfl))⟩
  · exact .inl ⟨_, _, _, .inr (.inr (.inr rfl))⟩
  · exact .inr ⟨_, _, rfl⟩
  · cases h

/-- I-7's static exclusion: no VEX.256 store to memory is in `S_vex`. -/
theorem not_vex_ymm_store (aw : Width) (m : AddrExpr) (src : AvxRegOrMem .W256) :
    ¬ S_vex (.avx aw .W256 (.vmovups (.mem m) src)) ∧
      ¬ S_vex (.avx aw .W256 (.vmovdqu (.mem m) src)) := by
  constructor <;>
  · rintro (⟨_, _, _, h | h | h | h⟩ | ⟨_, _, h⟩) <;> cases h

end KrakenRefinement.Sim.Vex
