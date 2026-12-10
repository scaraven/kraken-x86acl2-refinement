import KrakenRefinement.Manual.Sim.Common
import KrakenRefinement.Model.Dispatch

/-!
# Stage U2: the model has no semantics for the legacy three-byte maps `0F 38` and `0F 3A`

`two_byte_opcode_execute` on the escape bytes `38` and `3A` calls
`unimplemented_three_byte_opcode_decode_and_execute`, an `x86_model_error`, whatever the
mandatory prefix, REX byte and following bytes (the model's decoder reads no ModRM for these
escapes: `two_byte_opcode_modr_m_p` is false). This is the model-failure part of the six legacy
SSE forms of stage U2 (`pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`,
`sha256msg2`); their simulations are not landed (doc/design/EXTEND-3.md, "Not done").
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Manual

variable [SailChoice]

theorem dispatch_three_byte_error (pm sr tr pf mp rex modrm sib) (σ : XState) {esc : BitVec 8}
    (he : esc = 0x38#8 ∨ esc = 0x3A#8) :
    ∃ e σ', (two_byte_opcode_execute pm sr tr pf mp rex esc modrm sib).run σ = .error e σ' := by
  rcases he with rfl | rfl <;>
  simp +decide only [two_byte_opcode_execute, ext_two_byte_opcode_execute, Bool.false_eq_true,
    ↓reduceIte, unimplemented_three_byte_opcode_decode_and_execute] <;>
  exact ⟨_, _, rfl⟩

omit [SailChoice] in
/-- The model's decoder reads no ModRM after `0F 38` or `0F 3A`, for every mandatory prefix. -/
theorem three_byte_no_modrm (mp : BitVec 8) :
    two_byte_opcode_modr_m_p .Mode_64bit mp 0x38#8 = false ∧
      two_byte_opcode_modr_m_p .Mode_64bit mp 0x3A#8 = false := by
  revert mp; decide

end KrakenRefinement.Manual
