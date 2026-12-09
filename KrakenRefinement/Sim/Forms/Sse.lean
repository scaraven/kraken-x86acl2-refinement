import KrakenRefinement.Sim.Forms.Sse.Move
import KrakenRefinement.Sim.Forms.Sse.MoveMem
import KrakenRefinement.Sim.Forms.Sse.Arith
import KrakenRefinement.Sim.Forms.Sse.ArithMem
import KrakenRefinement.Sim.Lib.ClassifySound

/-!
# Stages E10, E13b and E14 (`S_sse`): the legacy SSE batch A-SSE, as landed

Batch A-SSE of `doc/design/EXTEND-ABC.md` §1.3, under `Enc.encX`, as a disjunction of batches.
Landed: `movups`, `movaps`, `movdqu`, `movdqa` between xmm registers (`SseMovRR`, both opcodes of
each, E10), and from or to memory addressed by a base register, an optional index and a
displacement, at address size 64 (`SseMovLoad`, `SseMovStore`, E13b); `paddd` and `pshufd`
between xmm registers (`SseArithRR`, E14) and from memory addressed the same way (`SseArithM`,
E14). Not landed (see the E14 status in EXTEND-ABC): rip-relative, base-less and address-size-32
memory operands.

`sseB` is a Boolean classifier for the batch, sound for `S_sse` (`sseB_sound`).
-/

namespace KrakenRefinement.Sim.Sse

/-- The instructions of batch E10 (A-SSE) proved so far. -/
def S_sse (i : Instr) : Prop :=
  SseMovRR i ∨ SseMovLoad i ∨ SseMovStore i ∨ SseArithRR i ∨ SseArithM i

theorem instrSim_sse : InstrSimFor Enc.encX S_sse :=
  instrSim_or instrSim_sseMovRR (instrSim_or instrSim_sseMovLoad
    (instrSim_or instrSim_sseMovStore (instrSim_or instrSim_sseArithRR instrSim_sseArithM)))

/-- Classifier for `S_sse`. -/
def sseB : Instr → Bool
  | .avx _ .W128 (.movups (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.movaps (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.movdqu (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.movdqa (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.movups (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W128 (.movaps (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W128 (.movdqu (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W128 (.movdqa (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W128 (.movups (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.movaps (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.movdqu (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx .W64 .W128 (.movdqa (.mem ⟨some (.reg _), _, _⟩) (.avx (.xmm _))) => true
  | .avx _ .W128 (.paddd (.avx (.xmm _)) (.avx (.xmm _))) => true
  | .avx _ .W128 (.pshufd (.avx (.xmm _)) (.avx (.xmm _)) _) => true
  | .avx .W64 .W128 (.paddd (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩)) => true
  | .avx .W64 .W128 (.pshufd (.avx (.xmm _)) (.mem ⟨some (.reg _), _, _⟩) _) => true
  | _ => false

theorem sseB_sound {i : Instr} (h : sseB i = true) : S_sse i := by
  unfold sseB at h
  split at h
  · exact .inl ⟨_, _, _, .inl rfl⟩
  · exact .inl ⟨_, _, _, .inr (.inl rfl)⟩
  · exact .inl ⟨_, _, _, .inr (.inr (.inl rfl))⟩
  · exact .inl ⟨_, _, _, .inr (.inr (.inr rfl))⟩
  · exact .inr (.inl ⟨_, _, _, _, .inl rfl⟩)
  · exact .inr (.inl ⟨_, _, _, _, .inr (.inl rfl)⟩)
  · exact .inr (.inl ⟨_, _, _, _, .inr (.inr (.inl rfl))⟩)
  · exact .inr (.inl ⟨_, _, _, _, .inr (.inr (.inr rfl))⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, _, .inl rfl⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, _, .inr (.inl rfl)⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, _, .inr (.inr (.inl rfl))⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, _, .inr (.inr (.inr rfl))⟩))
  · exact .inr (.inr (.inr (.inl (.inl ⟨_, _, _, rfl⟩))))
  · exact .inr (.inr (.inr (.inl (.inr ⟨_, _, _, _, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩))))
  · cases h

end KrakenRefinement.Sim.Sse
