import Out.Step
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register

/-! Probe P2 (v4.36 vendored model): the same 0x8B dispatch lemma by `simp only` with the
equation lemma and `eq_bits_nat` (the v4.29 probe C2 recipe), for comparison with P1. -/
variable [SailChoice]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem disp8B' (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x8B#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_rm pm sr tr pf rex 0x8B#8 modrm sib) := by
  simp only [one_byte_opcode_execute, ext_one_byte_opcode_execute, eq_bits_nat, Bool.false_eq_true,
    ↓reduceIte, BitVec.toNatInt]
  rfl

#print axioms disp8B'
