import KrakenRefinement.Sim.Forms.AddrAny.SseArith
import KrakenRefinement.Sim.Forms.AddrAny.VexMove
import KrakenRefinement.Sim.Forms.AddrAny.Vpaddd
import KrakenRefinement.Sim.Forms.AddrAny.Mulx
import KrakenRefinement.Sim.Lib.ClassifySound

/-!
# Stage S7 (`S_addrAnyX`): the vector, VEX and `mulx` memory forms at any address, under `encX`

The batch of the memory forms under `Enc.encX` with any address-size-64 operand (`mA :
AddrExpr`: a base register, `rip` or none, any index, any displacement), in group C
(`KR/Ext/SetX.lean`): the legacy SSE moves (`SseMovLoadAny`, `SseMovStoreAny`), `paddd`,
`pshufd` (`SsePadddMAny`, `SsePshufdMAny`), the VEX moves (`VexMovLoadAny`: xmm and ymm loads,
`VexMovStoreAny`: xmm stores; the ymm stores stay out, I-7), `vpaddd` (`VpadddMXAny`,
`VpadddMYAny`) and `mulx` (`MulxM64Any`, `MulxM32Any`): 20 cells.

`addrAnyXB` is a Boolean classifier for the batch, sound for `S_addrAnyX` (`addrAnyXB_sound`).
-/

namespace KrakenRefinement.Sim.AddrAny

/-- Stage S7's memory forms under `Enc.encX` with any address-size-64 operand. -/
def S_addrAnyX (i : Instr) : Prop :=
  SseMovLoadAny i ∨ SseMovStoreAny i ∨ SsePadddMAny i ∨ SsePshufdMAny i ∨ VexMovLoadAny i ∨
    VexMovStoreAny i ∨ VpadddMXAny i ∨ VpadddMYAny i ∨ MulxM64Any i ∨ MulxM32Any i

theorem instrSim_addrAnyX : InstrSimFor Enc.encX S_addrAnyX :=
  instrSim_or instrSim_sseMovLoadAny (instrSim_or instrSim_sseMovStoreAny
    (instrSim_or instrSim_padddMAny (instrSim_or instrSim_pshufdMAny
    (instrSim_or instrSim_vexMovLoadAny (instrSim_or instrSim_vexMovStoreAny
    (instrSim_or instrSim_vpadddMXAny (instrSim_or instrSim_vpadddMYAny
    (instrSim_or instrSim_mulxM64Any instrSim_mulxM32Any))))))))

/-- Classifier for `S_addrAnyX`. -/
def addrAnyXB : Instr → Bool
  | .avx .W64 .W128 (.movups (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.movaps (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.movdqu (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.movdqa (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.movups (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.movaps (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.movdqu (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.movdqa (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.paddd (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.pshufd (.avx (.xmm _)) (.mem _) _) => true
  | .avx .W64 .W128 (.vmovups (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W128 (.vmovdqu (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W256 (.vmovups (.avx (.ymm _)) (.mem _)) => true
  | .avx .W64 .W256 (.vmovdqu (.avx (.ymm _)) (.mem _)) => true
  | .avx .W64 .W128 (.vmovups (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.vmovdqu (.mem _) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.vpaddd (.avx (.xmm _)) (.avx (.xmm _)) (.mem _)) => true
  | .avx .W64 .W256 (.vpaddd (.avx (.ymm _)) (.avx (.ymm _)) (.mem _)) => true
  | .regular .W64 .W64 (.mulx (.low _ .W64) (.low _ .W64) (.mem _)) => true
  | .regular .W64 .W32 (.mulx (.low _ .W32) (.low _ .W32) (.mem _)) => true
  | _ => false

theorem addrAnyXB_sound {i : Instr} (h : addrAnyXB i = true) : S_addrAnyX i := by
  unfold addrAnyXB at h
  split at h
  · exact .inl ⟨_, _, .inl rfl⟩
  · exact .inl ⟨_, _, .inr (.inl rfl)⟩
  · exact .inl ⟨_, _, .inr (.inr (.inl rfl))⟩
  · exact .inl ⟨_, _, .inr (.inr (.inr rfl))⟩
  · exact .inr (.inl ⟨_, _, .inl rfl⟩)
  · exact .inr (.inl ⟨_, _, .inr (.inl rfl)⟩)
  · exact .inr (.inl ⟨_, _, .inr (.inr (.inl rfl))⟩)
  · exact .inr (.inl ⟨_, _, .inr (.inr (.inr rfl))⟩)
  · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, .inl rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, .inr (.inl rfl)⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, .inr (.inr (.inl rfl))⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, .inr (.inr (.inr rfl))⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, .inl rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, .inr rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩))))))))
  · cases h

end KrakenRefinement.Sim.AddrAny
