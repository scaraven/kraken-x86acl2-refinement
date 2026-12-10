import KrakenRefinement.Sim.Forms.AddrAny32X.SseArith
import KrakenRefinement.Sim.Forms.AddrAny32X.Vpaddd
import KrakenRefinement.Sim.Forms.AddrAny32X.Mulx
import KrakenRefinement.Sim.Forms.AddrAny32X.Bmi2
import KrakenRefinement.Sim.Lib.ClassifySound

/-!
# Stage T2 (`S_addrAny32X`): the vector, VEX and BMI2 memory forms at address size 32, under `encX`

The batch of the memory forms under `Enc.encX` at address size 32 (the `67` prefix; a base
register or none, any index, any displacement; there is no rip-relative operand at address size
32), in group C (`KR/Ext/SetX.lean`):
* S7's 20 cells of `S_addrAnyX` at address size 32: the legacy SSE moves (`SseMovLoadA32`,
  `SseMovStoreA32`), `paddd`, `pshufd` (`SseArithMA32`), the VEX moves (`VexMovLoad32`: xmm and ymm
  loads, `VexMovStore32`: xmm stores; the ymm stores stay out, I-7), `vpaddd` (`VpadddMXA32`,
  `VpadddMYA32`) and `mulx` (`MulxM64A32`, `MulxM32A32`);
* stage T2's own memory forms at address size 32: `vmovaps`/`vmovdqa` xmm and ymm loads and xmm
  stores (`VexMovALoad32`, `VexMovAStore32`), and `shlx`/`sarx`/`shrx`/`rorx` at 64 and 32 bits
  with a memory source (`Bmi2MA32`): 14 cells.

34 address-size-32 variants of existing cells (no new cells). `addrAny32XB` is a Boolean classifier
for the batch (two arms per variant: no base, a base register), sound for `S_addrAny32X`
(`addrAny32XB_sound`).
-/

namespace KrakenRefinement.Sim.AddrAny32X

/-- Stage T2's memory forms under `Enc.encX` at address size 32. -/
def S_addrAny32X (i : Instr) : Prop :=
  SseMovLoadA32 i ∨ SseMovStoreA32 i ∨ SseArithMA32 i ∨ VexMovLoad32 i ∨ VexMovStore32 i ∨
    VpadddMXA32 i ∨ VpadddMYA32 i ∨ MulxM64A32 i ∨ MulxM32A32 i ∨ VexMovALoad32 i ∨
    VexMovAStore32 i ∨ Bmi2MA32 i

theorem instrSim_addrAny32X : InstrSimFor Enc.encX S_addrAny32X :=
  instrSim_or instrSim_sseMovLoadA32 (instrSim_or instrSim_sseMovStoreA32
    (instrSim_or instrSim_sseArithMA32 (instrSim_or instrSim_vexMovLoad32
    (instrSim_or instrSim_vexMovStore32 (instrSim_or instrSim_vpadddMXA32
    (instrSim_or instrSim_vpadddMYA32 (instrSim_or instrSim_mulxM64A32
    (instrSim_or instrSim_mulxM32A32 (instrSim_or instrSim_vexMovALoad32
    (instrSim_or instrSim_vexMovAStore32 instrSim_bmi2MA32))))))))))

/-- Classifier for `SseMovLoadA32`. -/
def sseMovLoadA32B : Instr → Bool
  | .avx .W32 .W128 (.movups (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.movups (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W128 (.movaps (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.movaps (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W128 (.movdqu (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.movdqu (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W128 (.movdqa (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.movdqa (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

theorem sseMovLoadA32B_sound {i : Instr} (h : sseMovLoadA32B i = true) : SseMovLoadA32 i := by
  unfold sseMovLoadA32B at h
  split at h
  · exact ⟨_, none, _, _, .inl (rfl)⟩
  · exact ⟨_, some _, _, _, .inl (rfl)⟩
  · exact ⟨_, none, _, _, .inr (.inl (rfl))⟩
  · exact ⟨_, some _, _, _, .inr (.inl (rfl))⟩
  · exact ⟨_, none, _, _, .inr (.inr (.inl (rfl)))⟩
  · exact ⟨_, some _, _, _, .inr (.inr (.inl (rfl)))⟩
  · exact ⟨_, none, _, _, .inr (.inr (.inr (rfl)))⟩
  · exact ⟨_, some _, _, _, .inr (.inr (.inr (rfl)))⟩
  · cases h

/-- Classifier for `SseMovStoreA32`. -/
def sseMovStoreA32B : Instr → Bool
  | .avx .W32 .W128 (.movups (.mem ⟨none, _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.movups (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.movaps (.mem ⟨none, _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.movaps (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.movdqu (.mem ⟨none, _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.movdqu (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.movdqa (.mem ⟨none, _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.movdqa (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | _ => false

theorem sseMovStoreA32B_sound {i : Instr} (h : sseMovStoreA32B i = true) : SseMovStoreA32 i := by
  unfold sseMovStoreA32B at h
  split at h
  · exact ⟨_, none, _, _, .inl (rfl)⟩
  · exact ⟨_, some _, _, _, .inl (rfl)⟩
  · exact ⟨_, none, _, _, .inr (.inl (rfl))⟩
  · exact ⟨_, some _, _, _, .inr (.inl (rfl))⟩
  · exact ⟨_, none, _, _, .inr (.inr (.inl (rfl)))⟩
  · exact ⟨_, some _, _, _, .inr (.inr (.inl (rfl)))⟩
  · exact ⟨_, none, _, _, .inr (.inr (.inr (rfl)))⟩
  · exact ⟨_, some _, _, _, .inr (.inr (.inr (rfl)))⟩
  · cases h

/-- Classifier for `SseArithMA32`. -/
def sseArithMA32B : Instr → Bool
  | .avx .W32 .W128 (.paddd (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.paddd (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W128 (.pshufd (.avx (.xmm _)) (.mem ⟨none, _, _⟩) _) => true
  | .avx .W32 .W128 (.pshufd (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩) _) => true
  | _ => false

theorem sseArithMA32B_sound {i : Instr} (h : sseArithMA32B i = true) : SseArithMA32 i := by
  unfold sseArithMA32B at h
  split at h
  · exact .inl ⟨_, none, _, _, rfl⟩
  · exact .inl ⟨_, some _, _, _, rfl⟩
  · exact .inr ⟨_, none, _, _, _, rfl⟩
  · exact .inr ⟨_, some _, _, _, _, rfl⟩
  · cases h

/-- Classifier for `VexMovLoad32`. -/
def vexMovLoad32B : Instr → Bool
  | .avx .W32 .W128 (.vmovups (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.vmovups (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W128 (.vmovdqu (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.vmovdqu (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W256 (.vmovups (.avx (.ymm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W256 (.vmovups (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W256 (.vmovdqu (.avx (.ymm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W256 (.vmovdqu (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

theorem vexMovLoad32B_sound {i : Instr} (h : vexMovLoad32B i = true) : VexMovLoad32 i := by
  unfold vexMovLoad32B at h
  split at h
  · exact ⟨_, none, _, _, .inl (rfl)⟩
  · exact ⟨_, some _, _, _, .inl (rfl)⟩
  · exact ⟨_, none, _, _, .inr (.inl (rfl))⟩
  · exact ⟨_, some _, _, _, .inr (.inl (rfl))⟩
  · exact ⟨_, none, _, _, .inr (.inr (.inl (rfl)))⟩
  · exact ⟨_, some _, _, _, .inr (.inr (.inl (rfl)))⟩
  · exact ⟨_, none, _, _, .inr (.inr (.inr (rfl)))⟩
  · exact ⟨_, some _, _, _, .inr (.inr (.inr (rfl)))⟩
  · cases h

/-- Classifier for `VexMovStore32`. -/
def vexMovStore32B : Instr → Bool
  | .avx .W32 .W128 (.vmovups (.mem ⟨none, _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.vmovups (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.vmovdqu (.mem ⟨none, _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.vmovdqu (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | _ => false

theorem vexMovStore32B_sound {i : Instr} (h : vexMovStore32B i = true) : VexMovStore32 i := by
  unfold vexMovStore32B at h
  split at h
  · exact ⟨_, none, _, _, .inl (rfl)⟩
  · exact ⟨_, some _, _, _, .inl (rfl)⟩
  · exact ⟨_, none, _, _, .inr (rfl)⟩
  · exact ⟨_, some _, _, _, .inr (rfl)⟩
  · cases h

/-- Classifier for `VpadddMXA32`. -/
def vpadddMXA32B : Instr → Bool
  | .avx .W32 .W128 (.vpaddd (.avx (.xmm _)) (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.vpaddd (.avx (.xmm _)) (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

theorem vpadddMXA32B_sound {i : Instr} (h : vpadddMXA32B i = true) : VpadddMXA32 i := by
  unfold vpadddMXA32B at h
  split at h
  · exact ⟨_, _, none, _, _, rfl⟩
  · exact ⟨_, _, some _, _, _, rfl⟩
  · cases h

/-- Classifier for `VpadddMYA32`. -/
def vpadddMYA32B : Instr → Bool
  | .avx .W32 .W256 (.vpaddd (.avx (.ymm _)) (.avx (.ymm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W256 (.vpaddd (.avx (.ymm _)) (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

theorem vpadddMYA32B_sound {i : Instr} (h : vpadddMYA32B i = true) : VpadddMYA32 i := by
  unfold vpadddMYA32B at h
  split at h
  · exact ⟨_, _, none, _, _, rfl⟩
  · exact ⟨_, _, some _, _, _, rfl⟩
  · cases h

/-- Classifier for `MulxM64A32`. -/
def mulxM64A32B : Instr → Bool
  | .regular .W32 .W64 (.mulx (.low _ .W64) (.low _ .W64) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W64 (.mulx (.low _ .W64) (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

theorem mulxM64A32B_sound {i : Instr} (h : mulxM64A32B i = true) : MulxM64A32 i := by
  unfold mulxM64A32B at h
  split at h
  · exact ⟨_, _, none, _, _, rfl⟩
  · exact ⟨_, _, some _, _, _, rfl⟩
  · cases h

/-- Classifier for `MulxM32A32`. -/
def mulxM32A32B : Instr → Bool
  | .regular .W32 .W32 (.mulx (.low _ .W32) (.low _ .W32) (.mem ⟨none, _, _⟩)) => true
  | .regular .W32 .W32 (.mulx (.low _ .W32) (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

theorem mulxM32A32B_sound {i : Instr} (h : mulxM32A32B i = true) : MulxM32A32 i := by
  unfold mulxM32A32B at h
  split at h
  · exact ⟨_, _, none, _, _, rfl⟩
  · exact ⟨_, _, some _, _, _, rfl⟩
  · cases h

/-- Classifier for `VexMovALoad32`. -/
def vexMovALoad32B : Instr → Bool
  | .avx .W32 .W128 (.vmovaps (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.vmovaps (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W128 (.vmovdqa (.avx (.xmm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W128 (.vmovdqa (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W256 (.vmovaps (.avx (.ymm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W256 (.vmovaps (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W32 .W256 (.vmovdqa (.avx (.ymm _)) (.mem ⟨none, _, _⟩)) => true
  | .avx .W32 .W256 (.vmovdqa (.avx (.ymm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | _ => false

theorem vexMovALoad32B_sound {i : Instr} (h : vexMovALoad32B i = true) : VexMovALoad32 i := by
  unfold vexMovALoad32B at h
  split at h
  · exact ⟨_, none, _, _, .inl (rfl)⟩
  · exact ⟨_, some _, _, _, .inl (rfl)⟩
  · exact ⟨_, none, _, _, .inr (.inl (rfl))⟩
  · exact ⟨_, some _, _, _, .inr (.inl (rfl))⟩
  · exact ⟨_, none, _, _, .inr (.inr (.inl (rfl)))⟩
  · exact ⟨_, some _, _, _, .inr (.inr (.inl (rfl)))⟩
  · exact ⟨_, none, _, _, .inr (.inr (.inr (rfl)))⟩
  · exact ⟨_, some _, _, _, .inr (.inr (.inr (rfl)))⟩
  · cases h

/-- Classifier for `VexMovAStore32`. -/
def vexMovAStore32B : Instr → Bool
  | .avx .W32 .W128 (.vmovaps (.mem ⟨none, _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.vmovaps (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.vmovdqa (.mem ⟨none, _, _⟩) (.avx (.xmm _))) => true
  | .avx .W32 .W128 (.vmovdqa (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | _ => false

theorem vexMovAStore32B_sound {i : Instr} (h : vexMovAStore32B i = true) : VexMovAStore32 i := by
  unfold vexMovAStore32B at h
  split at h
  · exact ⟨_, none, _, _, .inl (rfl)⟩
  · exact ⟨_, some _, _, _, .inl (rfl)⟩
  · exact ⟨_, none, _, _, .inr (rfl)⟩
  · exact ⟨_, some _, _, _, .inr (rfl)⟩
  · cases h

/-- Classifier for `Bmi2MA32`. -/
def bmi2MA32B : Instr → Bool
  | .regular .W32 .W64 (.shlx (.low _ .W64) (.mem ⟨none, _, _⟩) (.low _ .W64)) => true
  | .regular .W32 .W64 (.shlx (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W64)) => true
  | .regular .W32 .W64 (.sarx (.low _ .W64) (.mem ⟨none, _, _⟩) (.low _ .W64)) => true
  | .regular .W32 .W64 (.sarx (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W64)) => true
  | .regular .W32 .W64 (.shrx (.low _ .W64) (.mem ⟨none, _, _⟩) (.low _ .W64)) => true
  | .regular .W32 .W64 (.shrx (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W64)) => true
  | .regular .W32 .W32 (.shlx (.low _ .W32) (.mem ⟨none, _, _⟩) (.low _ .W32)) => true
  | .regular .W32 .W32 (.shlx (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W32)) => true
  | .regular .W32 .W32 (.sarx (.low _ .W32) (.mem ⟨none, _, _⟩) (.low _ .W32)) => true
  | .regular .W32 .W32 (.sarx (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W32)) => true
  | .regular .W32 .W32 (.shrx (.low _ .W32) (.mem ⟨none, _, _⟩) (.low _ .W32)) => true
  | .regular .W32 .W32 (.shrx (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩) (.low _ .W32)) => true
  | .regular .W32 .W64 (.rorx (.low _ .W64) (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W64 (.rorx (.low _ .W64) (.mem ⟨some (.reg _), _, _⟩) _) => true
  | .regular .W32 .W32 (.rorx (.low _ .W32) (.mem ⟨none, _, _⟩) _) => true
  | .regular .W32 .W32 (.rorx (.low _ .W32) (.mem ⟨some (.reg _), _, _⟩) _) => true
  | _ => false

theorem bmi2MA32B_sound {i : Instr} (h : bmi2MA32B i = true) : Bmi2MA32 i := by
  unfold bmi2MA32B at h
  split at h
  · exact .inl ⟨_, _, none, _, _, rfl⟩
  · exact .inl ⟨_, _, some _, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, none, _, _, rfl⟩)
  · exact .inr (.inl ⟨_, _, some _, _, _, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, none, _, _, rfl⟩))
  · exact .inr (.inr (.inl ⟨_, _, some _, _, _, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, none, _, _, rfl⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_, _, some _, _, _, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, none, _, _, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, some _, _, _, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, none, _, _, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, some _, _, _, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, none, _, _, _, rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, some _, _, _, _, rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨_, none, _, _, _, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨_, some _, _, _, _, rfl⟩)))))))
  · cases h

/-- Classifier for `S_addrAny32X`. -/
def addrAny32XB (i : Instr) : Bool :=
  sseMovLoadA32B i ||
    sseMovStoreA32B i ||
    sseArithMA32B i ||
    vexMovLoad32B i ||
    vexMovStore32B i ||
    vpadddMXA32B i ||
    vpadddMYA32B i ||
    mulxM64A32B i ||
    mulxM32A32B i ||
    vexMovALoad32B i ||
    vexMovAStore32B i ||
    bmi2MA32B i

theorem addrAny32XB_sound {i : Instr} (h : addrAny32XB i = true) : S_addrAny32X i := by
  simp only [addrAny32XB, Bool.or_eq_true] at h
  rcases h with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
  · exact .inl (sseMovLoadA32B_sound h1)
  · exact .inr (.inl (sseMovStoreA32B_sound h2))
  · exact .inr (.inr (.inl (sseArithMA32B_sound h3)))
  · exact .inr (.inr (.inr (.inl (vexMovLoad32B_sound h4))))
  · exact .inr (.inr (.inr (.inr (.inl (vexMovStore32B_sound h5)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (vpadddMXA32B_sound h6))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (vpadddMYA32B_sound h7)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (mulxM64A32B_sound h8))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (mulxM32A32B_sound h9)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (vexMovALoad32B_sound h10))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (vexMovAStore32B_sound h11)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((bmi2MA32B_sound h12))))))))))))

end KrakenRefinement.Sim.AddrAny32X
