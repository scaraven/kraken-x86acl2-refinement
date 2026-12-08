import KrakenRefinement.Model.Forms.Narrow.Spec

/-!
# Stage E8 (`Narrow`), model side: opcode dispatch of the register forms

For a symbolic opcode in each list, with no `lock` prefix, `one_byte_opcode_execute` is:
* `dispatch_eg`: the E-G handler (`op r/m, reg`) for `00 01 08 09 20 21 28 29 30 31 38 39 84 85`
  (add or and sub xor cmp test, byte and full width), operation number `egNum op`;
* `dispatch_ge`: the G-E handler (`op reg, r/m`) for `02 03 0A 0B 22 23 2A 2B 32 33 3A 3B`,
  operation number `geNum op`.
Each is proved per opcode by unfolding the dispatch chain (`rfl`). The unfolding needs
`maxRecDepth 4000`: with the default limit `simp` hits "maximum recursion depth" on this chain.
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

end KrakenRefinement.Model.Narrow
