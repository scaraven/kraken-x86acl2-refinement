import KrakenRefinement.Model.Forms.Narrow.Spec
import KrakenRefinement.Model.Forms.AluImm.Acc

/-!
# Stage E8 (`Narrow`), model side: opcode dispatch of the register forms

For a symbolic opcode in each list, with no `lock` prefix, `one_byte_opcode_execute` is:
* `dispatch_eg`: the E-G handler (`op r/m, reg`) for `00 01 08 09 20 21 28 29 30 31 38 39 84 85`
  (add or and sub xor cmp test, byte and full width), operation number `egNum op`;
* `dispatch_ge`: the G-E handler (`op reg, r/m`) for `02 03 0A 0B 22 23 2A 2B 32 33 3A 3B`,
  operation number `geNum op`;
* `dispatch_acc8`: the accumulator handler (`op al/ax, imm`) for
  `04 05 0C 0D 24 25 2C 2D 34 35 3C 3D A8 A9`, operation number `acc8Num op`.
Each is proved per opcode by unfolding the dispatch chain (`rfl`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.Narrow

variable [SailChoice]

/-- The E-G opcodes of the batch. -/
def IsEG (op : BitVec 8) : Prop :=
  op = 0x00#8 ∨ op = 0x01#8 ∨ op = 0x08#8 ∨ op = 0x09#8 ∨ op = 0x20#8 ∨ op = 0x21#8 ∨
  op = 0x28#8 ∨ op = 0x29#8 ∨ op = 0x30#8 ∨ op = 0x31#8 ∨ op = 0x38#8 ∨ op = 0x39#8 ∨
  op = 0x84#8 ∨ op = 0x85#8

/-- The model's operation number of an E-G opcode. -/
def egNum (op : BitVec 8) : Nat :=
  if op = 0x00#8 ∨ op = 0x01#8 then 0 else if op = 0x08#8 ∨ op = 0x09#8 then 1 else
  if op = 0x20#8 ∨ op = 0x21#8 then 3 else if op = 0x28#8 ∨ op = 0x29#8 then 4 else
  if op = 0x30#8 ∨ op = 0x31#8 then 5 else if op = 0x38#8 ∨ op = 0x39#8 then 8 else 7

/-- The G-E opcodes of the batch. -/
def IsGE (op : BitVec 8) : Prop :=
  op = 0x02#8 ∨ op = 0x03#8 ∨ op = 0x0A#8 ∨ op = 0x0B#8 ∨ op = 0x22#8 ∨ op = 0x23#8 ∨
  op = 0x2A#8 ∨ op = 0x2B#8 ∨ op = 0x32#8 ∨ op = 0x33#8 ∨ op = 0x3A#8 ∨ op = 0x3B#8

/-- The model's operation number of a G-E opcode. -/
def geNum (op : BitVec 8) : Nat :=
  if op = 0x02#8 ∨ op = 0x03#8 then 0 else if op = 0x0A#8 ∨ op = 0x0B#8 then 1 else
  if op = 0x22#8 ∨ op = 0x23#8 then 3 else if op = 0x2A#8 ∨ op = 0x2B#8 then 4 else
  if op = 0x32#8 ∨ op = 0x33#8 then 5 else 8

/-- The accumulator opcodes of the batch. -/
def IsAcc8 (op : BitVec 8) : Prop :=
  op = 0x04#8 ∨ op = 0x05#8 ∨ op = 0x0C#8 ∨ op = 0x0D#8 ∨ op = 0x24#8 ∨ op = 0x25#8 ∨
  op = 0x2C#8 ∨ op = 0x2D#8 ∨ op = 0x34#8 ∨ op = 0x35#8 ∨ op = 0x3C#8 ∨ op = 0x3D#8 ∨
  op = 0xA8#8 ∨ op = 0xA9#8

/-- The model's operation number of an accumulator opcode. -/
def acc8Num (op : BitVec 8) : Nat :=
  if op = 0x04#8 ∨ op = 0x05#8 then 0 else if op = 0x0C#8 ∨ op = 0x0D#8 then 1 else
  if op = 0x24#8 ∨ op = 0x25#8 then 3 else if op = 0x2C#8 ∨ op = 0x2D#8 then 4 else
  if op = 0x34#8 ∨ op = 0x35#8 then 5 else if op = 0x3C#8 ∨ op = 0x3D#8 then 8 else 7

set_option maxRecDepth 4000 in
theorem dispatch_eg (sr tr pf rex op modrm sib) (h : IsEG op)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g (egNum op) .Mode_64bit sr tr pf rex op
        modrm sib := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, egNum]

set_option maxRecDepth 4000 in
theorem dispatch_ge (sr tr pf rex op modrm sib) (h : IsGE op)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e (geNum op) .Mode_64bit sr tr pf rex op modrm sib := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, geNum]

set_option maxRecDepth 4000 in
theorem dispatch_acc8 (sr tr pf rex op modrm sib) (h : IsAcc8 op)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i (acc8Num op) .Mode_64bit sr tr pf rex op
        modrm sib := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, acc8Num]

end KrakenRefinement.Model.Narrow
