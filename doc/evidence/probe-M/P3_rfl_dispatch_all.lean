import Out.Step
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register

/-! Probe P3: `rfl` dispatch for the remaining pilot opcodes and the two-byte jcc opcodes
0x80..0x8F for a symbolic opcode in that range (a 16-way split, then `rfl` each). The default
`maxRecDepth` (512) is too small for opcodes deep in the 255-level chain. -/
variable [SailChoice]

set_option maxRecDepth 1000 in
theorem disp8B_1000 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x8B#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_rm pm sr tr pf rex 0x8B#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem disp89 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x89#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_mr pm sr tr pf rex 0x89#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispC3 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xC3#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_ret pm sr tr pf rex 0xC3#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispE8 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xE8#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_call_e8_op_en_m pm sr tr pf rex 0xE8#8 modrm sib) := by
  rfl

theorem disp0F (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x0F#8 modrm sib =
      two_byte_opcode_decode_and_execute pm sr tr pf rex 0x0F#8 := by
  rfl

set_option maxRecDepth 4000 in
theorem dispJcc (pm sr tr pf mp rex op modrm sib) (h1 : 0x80 ≤ op.toNat) (h2 : op.toNat ≤ 0x8F) :
    two_byte_opcode_execute pm sr tr pf mp rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_two_byte_jcc pm sr tr pf rex op modrm sib) := by
  obtain ⟨⟨n, hn⟩⟩ := op
  simp only [BitVec.toNat_ofFin] at h1 h2
  have : n = 0x80 ∨ n = 0x81 ∨ n = 0x82 ∨ n = 0x83 ∨ n = 0x84 ∨ n = 0x85 ∨ n = 0x86 ∨
      n = 0x87 ∨ n = 0x88 ∨ n = 0x89 ∨ n = 0x8A ∨ n = 0x8B ∨ n = 0x8C ∨ n = 0x8D ∨ n = 0x8E ∨
      n = 0x8F := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

#print axioms disp89
#print axioms dispC3
#print axioms dispE8
#print axioms disp0F
#print axioms dispJcc
