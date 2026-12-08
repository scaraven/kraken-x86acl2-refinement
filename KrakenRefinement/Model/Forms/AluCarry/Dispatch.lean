import KrakenRefinement.Model.Forms.AluCarry.Spec
import KrakenRefinement.Model.Lib.AluDispatch

/-!
# Batch `AluCarry`, model side: opcode dispatch of `adc` (`11`/`13`) and `sbb` (`19`/`1B`)

`dispatch_XX_raw`: the `one_byte_opcode_execute` chain at opcode `XX` (by `rfl`, as
`Model/Lib/AluDispatch.lean`); `dispatch_XX`: the same under the prefix vector `pfOf XX 1` of a
REX-prefixed instruction, in the shape `alu_eg_rr_run`/`alu_ge_rr_run` take. The handler numbers
are the model's: 2 is `adc`, 6 is `sbb` (`gpr_arith_logic_spec_8`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.AluCarry

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_11_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x11#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool)
          then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 2 pm sr tr pf rex 0x11#8 modrm sib) := by
  rfl

theorem dispatch_11 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x11#8 1#4) rex 0x11#8 modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 2 .Mode_64bit sr tr (pfOf 0x11#8 1#4) rex
        0x11#8 modrm 0#8 := by
  rw [dispatch_11_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_13_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x13#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 2 pm sr tr pf rex 0x13#8 modrm sib) := by
  rfl

theorem dispatch_13 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x13#8 1#4) rex 0x13#8 modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 2 .Mode_64bit sr tr (pfOf 0x13#8 1#4) rex
        0x13#8 modrm 0#8 := by
  rw [dispatch_13_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_19_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x19#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool)
          then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 6 pm sr tr pf rex 0x19#8 modrm sib) := by
  rfl

theorem dispatch_19 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x19#8 1#4) rex 0x19#8 modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 6 .Mode_64bit sr tr (pfOf 0x19#8 1#4) rex
        0x19#8 modrm 0#8 := by
  rw [dispatch_19_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_1B_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x1B#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 6 pm sr tr pf rex 0x1B#8 modrm sib) := by
  rfl

theorem dispatch_1B (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x1B#8 1#4) rex 0x1B#8 modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 6 .Mode_64bit sr tr (pfOf 0x1B#8 1#4) rex
        0x1B#8 modrm 0#8 := by
  rw [dispatch_1B_raw]; simp [pfOf_lck]

end KrakenRefinement.Model.AluCarry
