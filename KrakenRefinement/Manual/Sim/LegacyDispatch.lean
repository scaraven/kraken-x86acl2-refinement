import KrakenRefinement.Manual.Sim.Common
import KrakenRefinement.Model.Dispatch
import KrakenRefinement.Model.Fetch

/-!
# Stage U2: the model has no semantics for the legacy three-byte forms of stage U2

`two_byte_opcode_execute` on the escape bytes `38` and `3A` reads no ModRM (`three_byte_no_modrm`)
and calls `three_byte_opcode_decode_and_execute` (`two_byte_three_byte`), which fetches the third
opcode byte and dispatches on the `0F 38` and `0F 3A` maps. MOVBE, ADCX and ADOX have semantics
there, so the escape bytes alone do not make the model fail. The opcode bytes of the six legacy
SSE forms of stage U2 (`U2Op3`: `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`,
`sha256msg2`) reach only `x86_fault` or `x86_model_error`, whatever the mandatory prefix, REX
byte, ModRM and SIB (`three_byte_error`). Which of the two they reach (today "Opcode
Unimplemented", the case `xstepM` relies on) is pinned by `test/ModelSmoke.lean` on that file's
start state, for register operands and the prefixes listed there, not here. This
is the model-failure part of those forms, used by their simulations (`Manual/Sim/Legacy.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Manual

variable [SailChoice]

/-! ## Proof helpers -/

theorem run_bind_error_aux {α β} (x : SailM α) (f : α → SailM β) (σ : XState)
    (hf : ∀ a s, ∃ e s', (f a).run s = .error e s') :
    ∃ e σ', (x >>= f).run σ = .error e σ' := by
  rw [run_bind]
  cases x.run σ with
  | ok a s => exact hf a s
  | error e s => exact ⟨_, _, rfl⟩

theorem fault_error_aux {α} (msg : String) (σ : XState) :
    ∃ e σ', (x86_fault msg : SailM α).run σ = .error e σ' := ⟨_, _, rfl⟩

theorem model_error_error_aux {α} (msg : String) (σ : XState) :
    ∃ e σ', (x86_model_error msg : SailM α).run σ = .error e σ' := ⟨_, _, rfl⟩

/-! ## The model fails on stage U2's three-byte opcodes -/

/-- `0F 38 00` and `0F 38 CB/CC/CD` fail for every mandatory prefix, REX, ModRM and SIB. -/
theorem first_three_byte_error (pm sr tr pf mp rex modrm sib) (σ : XState) {opc : BitVec 8}
    (h : opc = 0x00#8 ∨ opc = 0xCB#8 ∨ opc = 0xCC#8 ∨ opc = 0xCD#8) :
    ∃ e σ', (first_three_byte_opcode_execute pm sr tr pf mp rex opc modrm sib).run σ =
      .error e σ' := by
  rcases h with rfl | rfl | rfl | rfl <;>
  simp +decide only [first_three_byte_opcode_execute, ↓reduceIte] <;>
  repeat' split
  all_goals first
    | exact fault_error_aux _ _
    | exact model_error_error_aux _ _
    | exact run_bind_error_aux _ _ _ fun _ _ => model_error_error_aux _ _

/-- `0F 3A 0E` and `0F 3A 0F` fail for every mandatory prefix, REX, ModRM and SIB. -/
theorem second_three_byte_error (pm sr tr pf mp rex modrm sib) (σ : XState) {opc : BitVec 8}
    (h : opc = 0x0E#8 ∨ opc = 0x0F#8) :
    ∃ e σ', (second_three_byte_opcode_execute pm sr tr pf mp rex opc modrm sib).run σ =
      .error e σ' := by
  rcases h with rfl | rfl <;>
  simp +decide only [second_three_byte_opcode_execute, ↓reduceIte]
  all_goals repeat' split
  all_goals first
    | exact fault_error_aux _ _
    | exact model_error_error_aux _ _
    | exact run_bind_error_aux _ _ _ fun _ _ => model_error_error_aux _ _

/-- On the escape bytes `38` and `3A` the two-byte dispatcher hands over to the three-byte one. -/
theorem two_byte_three_byte (pm sr tr pf mp rex modrm sib) {esc : BitVec 8}
    (he : esc = 0x38#8 ∨ esc = 0x3A#8) :
    two_byte_opcode_execute pm sr tr pf mp rex esc modrm sib =
      three_byte_opcode_decode_and_execute pm sr tr pf rex esc := by
  rcases he with rfl | rfl <;>
  simp +decide only [two_byte_opcode_execute, ext_two_byte_opcode_execute, Bool.false_eq_true,
    ↓reduceIte]

/-- The opcodes of stage U2's legacy forms in the three-byte maps: `0F 38 00` (`pshufb`),
`0F 38 CB/CC/CD` (`sha256rnds2`, `sha256msg1`, `sha256msg2`), `0F 3A 0E/0F` (`pblendw`,
`palignr`). -/
def U2Op3 (esc opc : BitVec 8) : Prop :=
  esc = 0x38#8 ∧ (opc = 0x00#8 ∨ opc = 0xCB#8 ∨ opc = 0xCC#8 ∨ opc = 0xCD#8) ∨
    esc = 0x3A#8 ∧ (opc = 0x0E#8 ∨ opc = 0x0F#8)

/-- The three-byte dispatcher fails when the byte at `x` is a `U2Op3` opcode for `esc`. -/
theorem three_byte_error {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (x : BitVec 64) {esc opc : BitVec 8}
    (hb : σ.mem[memKey x]? = some opc) (hop : U2Op3 esc opc) (sr pf rex) :
    ∃ e σ', (three_byte_opcode_decode_and_execute .Mode_64bit sr (x.setWidth 48) pf rex
      esc).run σ = .error e σ' := by
  unfold three_byte_opcode_decode_and_execute
  rw [run_bind_ok (rme08_fetch_run h hrip x hb)]
  refine run_bind_error_aux _ _ _ fun _ _ => ?_
  refine run_bind_error_aux _ _ _ fun _ _ => ?_
  refine run_bind_error_aux _ _ _ fun _ _ => ?_
  refine run_bind_error_aux _ _ _ fun _ _ => ?_
  refine run_bind_error_aux _ _ _ fun _ _ => ?_
  refine run_bind_error_aux _ _ _ fun _ s => ?_
  rcases hop with ⟨rfl, hop⟩ | ⟨rfl, hop⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    exact first_three_byte_error _ _ _ _ _ _ _ _ s hop
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    exact second_three_byte_error _ _ _ _ _ _ _ _ s hop

omit [SailChoice] in
/-- The model's decoder reads no ModRM after `0F 38` or `0F 3A`, for every mandatory prefix. -/
theorem three_byte_no_modrm (mp : BitVec 8) :
    two_byte_opcode_modr_m_p .Mode_64bit mp 0x38#8 = false ∧
      two_byte_opcode_modr_m_p .Mode_64bit mp 0x3A#8 = false := by
  revert mp; decide

end KrakenRefinement.Manual
