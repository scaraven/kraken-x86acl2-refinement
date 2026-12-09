import KrakenRefinement.Model.Forms.NarrowCarry.Spec

/-!
# Stage S6 (`NarrowCarry`), model side: opcode dispatch of `adc`/`sbb` on registers

For an opcode in each list, with no `lock` prefix, `one_byte_opcode_execute` is:
* `dispatchC_eg`: the E-G handler (`op r/m, reg`) for `10 11 18 19`, operation number
  `egcNum op` (2 = `adc`, 6 = `sbb`);
* `dispatchC_ge`: the G-E handler (`op reg, r/m`) for `12 13 1A 1B`, operation number `gecNum op`;
* `dispatchC_acc`: the accumulator handler (`op al/ax, imm`) for `14 15 1C 1D`, operation number
  `acccNum op`.
The twins of `dispatch_eg`/`dispatch_ge` (`Model/Forms/Narrow/Dispatch.lean`) for the carry
opcodes, which those lists leave out.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.NarrowCarry

variable [SailChoice]

/-- The E-G opcodes of `adc`/`sbb`. -/
def IsEGc (op : BitVec 8) : Prop := op = 0x10#8 ∨ op = 0x11#8 ∨ op = 0x18#8 ∨ op = 0x19#8

/-- The model's operation number of an E-G carry opcode. -/
def egcNum (op : BitVec 8) : Nat := if op = 0x10#8 ∨ op = 0x11#8 then 2 else 6

/-- The G-E opcodes of `adc`/`sbb`. -/
def IsGEc (op : BitVec 8) : Prop := op = 0x12#8 ∨ op = 0x13#8 ∨ op = 0x1A#8 ∨ op = 0x1B#8

/-- The model's operation number of a G-E carry opcode. -/
def gecNum (op : BitVec 8) : Nat := if op = 0x12#8 ∨ op = 0x13#8 then 2 else 6

set_option maxRecDepth 4000 in
theorem dispatchC_eg (sr tr pf rex op modrm sib) (h : IsEGc op)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g (egcNum op) .Mode_64bit sr tr pf rex op
        modrm sib := by
  rcases h with rfl | rfl | rfl | rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, egcNum]

set_option maxRecDepth 4000 in
theorem dispatchC_ge (sr tr pf rex op modrm sib) (h : IsGEc op)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e (gecNum op) .Mode_64bit sr tr pf rex op modrm sib := by
  rcases h with rfl | rfl | rfl | rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, gecNum]

/-- The accumulator opcodes of `adc`/`sbb`. -/
def IsAccC (op : BitVec 8) : Prop := op = 0x14#8 ∨ op = 0x15#8 ∨ op = 0x1C#8 ∨ op = 0x1D#8

/-- The model's operation number of an accumulator carry opcode. -/
def acccNum (op : BitVec 8) : Nat := if op = 0x14#8 ∨ op = 0x15#8 then 2 else 6

set_option maxRecDepth 4000 in
theorem dispatchC_acc (sr tr pf rex op modrm sib) (h : IsAccC op)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i (acccNum op) .Mode_64bit sr tr pf rex op
        modrm sib := by
  rcases h with rfl | rfl | rfl | rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, acccNum]

end KrakenRefinement.Model.NarrowCarry
