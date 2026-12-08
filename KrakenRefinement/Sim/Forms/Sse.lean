import KrakenRefinement.Sim.Forms.Sse.Move
import KrakenRefinement.Sim.Lib.ClassifySound

/-!
# Stage E10 (`S_sse`): the legacy SSE batch A-SSE, as landed

Batch A-SSE of `doc/design/EXTEND-ABC.md` §1.3, under `Enc.encX`. Landed: `movups`, `movaps`,
`movdqu`, `movdqa` between xmm registers (`SseMovRR`, both opcodes of each). Not landed (see the
E10 status in EXTEND-ABC §5.1): the memory forms of the four moves, `paddd` and `pshufd`.

`sseB` is a Boolean classifier for the batch, sound for `S_sse` (`sseB_sound`).
-/

namespace KrakenRefinement.Sim.Sse

/-- The instructions of batch E10 (A-SSE) proved so far. -/
def S_sse (i : Instr) : Prop := SseMovRR i

theorem instrSim_sse : InstrSimFor Enc.encX S_sse := instrSim_sseMovRR

/-- Classifier for `S_sse`. -/
def sseB : Instr → Bool
  | .avx _ .W128 (.movups (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.movaps (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.movdqu (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.movdqa (.avx (.xmm _)) (.avx (.xmm _))) => true
  | _ => false

theorem sseB_sound {i : Instr} (h : sseB i = true) : S_sse i := by
  unfold sseB at h
  split at h
  · exact ⟨_, _, _, .inl rfl⟩
  · exact ⟨_, _, _, .inr (.inl rfl)⟩
  · exact ⟨_, _, _, .inr (.inr (.inl rfl))⟩
  · exact ⟨_, _, _, .inr (.inr (.inr rfl))⟩
  · cases h

end KrakenRefinement.Sim.Sse
