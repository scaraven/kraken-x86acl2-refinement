import Out.Step
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register

/-! Probe P1 (v4.36 vendored model): one-byte dispatch lemmas by definitional unfolding.
`rfl` lets the kernel/elaborator walk the `if eq_bits_nat opcode k` chain with a literal opcode;
ModRM, SIB, prefixes, REX and the rips stay symbolic. -/
variable [SailChoice]

theorem disp01 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x01#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool)
            then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 0 pm sr tr pf rex 0x01#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem disp8B (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x8B#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_rm pm sr tr pf rex 0x8B#8 modrm sib) := by
  rfl

#print axioms disp01
#print axioms disp8B
