import Out
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register

-- dispatch lemma for opcode 0x01 with symbolic modrm/sib/prefixes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
set_option profiler true in
theorem disp01 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x01#8 modrm sib =
      (if ext_one_byte_opcode_execute pm sr tr pf rex 0x01#8 modrm sib then pure () else do
        if ((_get_modr_m_mod modrm) == 0b11#2 && (0xF0#8 == _get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
        x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g 0 pm sr tr pf rex 0x01#8 modrm sib) := by
  rw [one_byte_opcode_execute]; simp only [eq_bits_nat]; rfl

-- dispatch for opcode 0x8B (mov r64, r/m64), deep in the chain: time simp reduction
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
set_option profiler true in
example (pm sr tr pf rex modrm sib) (P : SailM Unit → Prop) (h : P (x86_mov_op_en_rm pm sr tr pf rex 0x8B#8 modrm sib)) :
    P (one_byte_opcode_execute pm sr tr pf rex 0x8B#8 modrm sib) := by
  simp only [one_byte_opcode_execute, ext_one_byte_opcode_execute, eq_bits_nat, Bool.false_eq_true, if_false, reduceIte]
  sorry

-- register read through ExtDHashMap, symbolic state
set_option profiler true in
theorem rgfi0 (σ : SequentialState RegisterType trivialChoiceSource) (v : BitVec 64)
    (h : σ.regs.get? rax = some v) : (rgfi 0).run σ = .ok v σ := by
  simp [rgfi, read_gpr, readReg, regval_from_reg, h, EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
