import KrakenRefinement.Model.Lib.AluRR

/-!
# Opcode dispatch for the ALU group (register-register forms)

`dispatch_XX_raw`: the `one_byte_opcode_execute` chain at opcode `XX` (by `rfl`, as in
`Model/Dispatch.lean`); `dispatch_XX`: the same under the prefix vector `pfOf XX 1` of a
REX-prefixed instruction, in the shape `alu_eg_rr_run`/`alu_ge_rr_run` take.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_09_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x09#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 1 pm sr tr pf rex 0x09#8 modrm sib) := by
  rfl

theorem dispatch_09 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x09#8 1#4) rex 0x09#8 modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 1 .Mode_64bit sr tr (pfOf 0x09#8 1#4) rex
        0x09#8 modrm 0#8 := by
  rw [dispatch_09_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_21_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x21#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 3 pm sr tr pf rex 0x21#8 modrm sib) := by
  rfl

theorem dispatch_21 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x21#8 1#4) rex 0x21#8 modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 3 .Mode_64bit sr tr (pfOf 0x21#8 1#4) rex
        0x21#8 modrm 0#8 := by
  rw [dispatch_21_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_29_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x29#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 4 pm sr tr pf rex 0x29#8 modrm sib) := by
  rfl

theorem dispatch_29 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x29#8 1#4) rex 0x29#8 modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 4 .Mode_64bit sr tr (pfOf 0x29#8 1#4) rex
        0x29#8 modrm 0#8 := by
  rw [dispatch_29_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_31_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x31#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 5 pm sr tr pf rex 0x31#8 modrm sib) := by
  rfl

theorem dispatch_31 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x31#8 1#4) rex 0x31#8 modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 5 .Mode_64bit sr tr (pfOf 0x31#8 1#4) rex
        0x31#8 modrm 0#8 := by
  rw [dispatch_31_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_39_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x39#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 8 pm sr tr pf rex 0x39#8 modrm sib) := by
  rfl

theorem dispatch_39 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x39#8 1#4) rex 0x39#8 modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 8 .Mode_64bit sr tr (pfOf 0x39#8 1#4) rex
        0x39#8 modrm 0#8 := by
  rw [dispatch_39_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_85_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x85#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 7 pm sr tr pf rex 0x85#8 modrm sib) := by
  rfl

theorem dispatch_85 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x85#8 1#4) rex 0x85#8 modrm 0#8 =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 7 .Mode_64bit sr tr (pfOf 0x85#8 1#4) rex
        0x85#8 modrm 0#8 := by
  rw [dispatch_85_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_0B_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x0B#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 1 pm sr tr pf rex 0x0B#8 modrm sib) := by
  rfl

theorem dispatch_0B (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x0B#8 1#4) rex 0x0B#8 modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 1 .Mode_64bit sr tr (pfOf 0x0B#8 1#4) rex
        0x0B#8 modrm 0#8 := by
  rw [dispatch_0B_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_23_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x23#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 3 pm sr tr pf rex 0x23#8 modrm sib) := by
  rfl

theorem dispatch_23 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x23#8 1#4) rex 0x23#8 modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 3 .Mode_64bit sr tr (pfOf 0x23#8 1#4) rex
        0x23#8 modrm 0#8 := by
  rw [dispatch_23_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_2B_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x2B#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 4 pm sr tr pf rex 0x2B#8 modrm sib) := by
  rfl

theorem dispatch_2B (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x2B#8 1#4) rex 0x2B#8 modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 4 .Mode_64bit sr tr (pfOf 0x2B#8 1#4) rex
        0x2B#8 modrm 0#8 := by
  rw [dispatch_2B_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_33_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x33#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 5 pm sr tr pf rex 0x33#8 modrm sib) := by
  rfl

theorem dispatch_33 (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x33#8 1#4) rex 0x33#8 modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 5 .Mode_64bit sr tr (pfOf 0x33#8 1#4) rex
        0x33#8 modrm 0#8 := by
  rw [dispatch_33_raw]; simp [pfOf_lck]

set_option maxRecDepth 4000 in
theorem dispatch_3B_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x3B#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 8 pm sr tr pf rex 0x3B#8 modrm sib) := by
  rfl

theorem dispatch_3B (sr tr rex modrm) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf 0x3B#8 1#4) rex 0x3B#8 modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 8 .Mode_64bit sr tr (pfOf 0x3B#8 1#4) rex
        0x3B#8 modrm 0#8 := by
  rw [dispatch_3B_raw]; simp [pfOf_lck]

end KrakenRefinement.Model
