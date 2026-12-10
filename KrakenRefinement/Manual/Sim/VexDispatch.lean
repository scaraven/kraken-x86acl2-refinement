import KrakenRefinement.Manual.Sim.Common
import KrakenRefinement.Model.Forms.Vex.Padd

/-!
# Stage U2: the model has no semantics for the VEX moves `6E`, `7E`, `D6`

`dispatch_vmov_error`: `vex_0f_execute` on opcode `6E`, `7E` or `D6` with VEX.pp = 1 (`66`) or 2
(`F3`) and VEX.L = 0 fails in every state: every branch the model's dispatcher has for these
opcodes ends in `x86_model_error "Opcode Unimplemented in x86isa!"` (after an exception check)
or in a #UD fault.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Vex

namespace KrakenRefinement.Manual

variable [SailChoice]

theorem x86_fault_run_error {α} (msg : String) (σ : XState) :
    ∃ e σ', (x86_fault msg : SailM α).run σ = .error e σ' := ⟨_, _, rfl⟩

theorem dispatch_vmov_error (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    {opc : BitVec 8} (hopc : opc = 0x6E#8 ∨ opc = 0x7E#8 ∨ opc = 0xD6#8)
    (hpp : d.pp = 1#2 ∨ d.pp = 2#2) (hl : d.l = 0#1) (σ : XState) :
    ∃ e σ', (vex_0f_execute pm sr tr pf rex vp opc modrm sib).run σ = .error e σ' := by
  rcases hopc with rfl | rfl | rfl <;> rcases hpp with hpp | hpp <;>
  simp +decide only [vex_0f_execute, ext_vex_0f_execute, Bool.false_eq_true, ↓reduceIte, hd.pp,
    hd.l, hpp, hl, pure_bind, hd.vvvv, hd.w] <;>
  (repeat' split) <;>
  first | exact run_model_error _ _ σ | exact x86_fault_run_error _ σ

end KrakenRefinement.Manual
