import KrakenRefinement.Sim.Forms.VexA.Move
import KrakenRefinement.Sim.Forms.VexA.Bmi2Mem

/-!
# Stage T2 batch `S_vexA`: `vmovaps`/`vmovdqa`, and BMI2 with a memory source

Group C (`KR/Ext/SetX.lean`), under `Enc.encX`, 18 cells:
* `vmovaps`/`vmovdqa` (upstream Kraken operations, `Sim/Forms/VexA/Move.lean`): xmm and ymm
  register-register at every address size (`VexMovARR`), xmm and ymm loads (`VexMovALoadAny`) and
  xmm stores (`VexMovAStoreAny`) with any address-size-64 operand: 10 cells. The ymm stores stay
  out (I-7, as for `vmovups`/`vmovdqu`).
* `shlx`/`sarx`/`shrx`/`rorx` at 64 and 32 bits with a memory source, any address-size-64
  operand (`Bmi2MAny`, `Sim/Forms/VexA/Bmi2Mem.lean`): 8 cells.

Address size 32 is not here for these forms.

`vexAB` is a Boolean classifier for the batch, sound for `S_vexA` (`vexAB_sound`).
-/

namespace KrakenRefinement.Sim.VexA

/-- Stage T2's forms. -/
def S_vexA (i : Instr) : Prop :=
  VexMovARR i ∨ VexMovALoadAny i ∨ VexMovAStoreAny i ∨ Bmi2MAny i

theorem instrSim_vexA : InstrSimFor Enc.encX S_vexA :=
  instrSim_or instrSim_vexMovARR (instrSim_or instrSim_vexMovALoadAny
    (instrSim_or instrSim_vexMovAStoreAny instrSim_bmi2MAny))

/-- Classifier for `S_vexA`. -/
def vexAB : Instr → Bool
  | .avx _ .W128 (.vmovaps (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.vmovdqa (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W256 (.vmovaps (.avx (.ymm _)) (.avx (.ymm _))) => true
  | .avx _ .W256 (.vmovdqa (.avx (.ymm _)) (.avx (.ymm _))) => true
  | .avx .W64 .W128 (.vmovaps (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.vmovdqa (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W256 (.vmovaps (.avx (.ymm _)) (.mem _)) => true
  | .avx .W64 .W256 (.vmovdqa (.avx (.ymm _)) (.mem _)) => true
  | .avx .W64 .W128 (.vmovaps (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.vmovdqa (.mem _) (.avx (.xmm _))) => true
  | .regular .W64 .W64 (.shlx (.low _ .W64) (.mem _) (.low _ .W64)) => true
  | .regular .W64 .W64 (.sarx (.low _ .W64) (.mem _) (.low _ .W64)) => true
  | .regular .W64 .W64 (.shrx (.low _ .W64) (.mem _) (.low _ .W64)) => true
  | .regular .W64 .W32 (.shlx (.low _ .W32) (.mem _) (.low _ .W32)) => true
  | .regular .W64 .W32 (.sarx (.low _ .W32) (.mem _) (.low _ .W32)) => true
  | .regular .W64 .W32 (.shrx (.low _ .W32) (.mem _) (.low _ .W32)) => true
  | .regular .W64 .W64 (.rorx (.low _ .W64) (.mem _) _) => true
  | .regular .W64 .W32 (.rorx (.low _ .W32) (.mem _) _) => true
  | _ => false

theorem vexAB_sound {i : Instr} (h : vexAB i = true) : S_vexA i := by
  unfold vexAB at h
  split at h
  · exact .inl ⟨_, _, _, .inl rfl⟩
  · exact .inl ⟨_, _, _, .inr (.inl rfl)⟩
  · exact .inl ⟨_, _, _, .inr (.inr (.inl rfl))⟩
  · exact .inl ⟨_, _, _, .inr (.inr (.inr rfl))⟩
  · exact .inr <| .inl ⟨_, _, .inl rfl⟩
  · exact .inr <| .inl ⟨_, _, .inr (.inl rfl)⟩
  · exact .inr <| .inl ⟨_, _, .inr (.inr (.inl rfl))⟩
  · exact .inr <| .inl ⟨_, _, .inr (.inr (.inr rfl))⟩
  · exact .inr <| .inr <| .inl ⟨_, _, .inl rfl⟩
  · exact .inr <| .inr <| .inl ⟨_, _, .inr rfl⟩
  · exact .inr <| .inr <| .inr <| .inl ⟨_, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨_, _, _, rfl⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨_, _, _, rfl⟩
  · cases h

end KrakenRefinement.Sim.VexA
