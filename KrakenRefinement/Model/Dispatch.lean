import Out.Step

/-!
# Opcode dispatch (DESIGN §6.3, strategy point 4; evidence: doc/evidence/probe-M)

`one_byte_opcode_execute` is a 255-level `if` chain on the opcode. With a literal opcode and
everything else symbolic, `rfl` walks it (about 0.1 CPU-s per lemma). The default `maxRecDepth`
(512) is too small for opcodes deep in the chain; 4000 is set locally for those lemmas.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem dispatch_01 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x01#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool)
            then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 0 pm sr tr pf rex 0x01#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_8B (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x8B#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_rm pm sr tr pf rex 0x8B#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_89 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x89#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_mr pm sr tr pf rex 0x89#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_C3 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xC3#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_ret pm sr tr pf rex 0xC3#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_E8 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xE8#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_call_e8_op_en_m pm sr tr pf rex 0xE8#8 modrm sib) := by
  rfl

theorem dispatch_0F (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x0F#8 modrm sib =
      two_byte_opcode_decode_and_execute pm sr tr pf rex 0x0F#8 := by
  rfl

set_option maxRecDepth 4000 in
/-- The two-byte jcc opcodes 0x80..0x8F, for a symbolic opcode. -/
theorem dispatch_jcc (pm sr tr pf mp rex op modrm sib) (h1 : 0x80 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x8F) :
    two_byte_opcode_execute pm sr tr pf mp rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_two_byte_jcc pm sr tr pf rex op modrm sib) := by
  have : op = 0x80#8 ∨ op = 0x81#8 ∨ op = 0x82#8 ∨ op = 0x83#8 ∨ op = 0x84#8 ∨ op = 0x85#8 ∨
      op = 0x86#8 ∨ op = 0x87#8 ∨ op = 0x88#8 ∨ op = 0x89#8 ∨ op = 0x8A#8 ∨ op = 0x8B#8 ∨
      op = 0x8C#8 ∨ op = 0x8D#8 ∨ op = 0x8E#8 ∨ op = 0x8F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

end KrakenRefinement.Model
