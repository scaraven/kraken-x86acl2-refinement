import KrakenRefinement.Model.Lib.Setcc

/-!
# Batch B1 (`AluReg`), model side: `cmovcc r64, r64` (`REX.W 0F 40+cc /r`, mod = 11)

The two-byte handler lemma for `0F 40..4F`, after the `setcc_exec_run` template:
* `dispatch_cmovcc`, `cmov_op_facts`: the opcodes `0x40..0x4F`, symbolic;
* `cmov_cond_run`: the condition is `ccHolds` of the opcode's low nibble (through
  `cond_spec_lowNibble` and the jcc table `jcc_cond_run`, as for setcc);
* `cmov_exec_run`: the two-byte decode and `x86_cmovcc` at operand size 8 with a register
  source, after the one-byte stage (`L` bytes up to and including `0F`, prefix count `pn`). The
  destination is written when the condition holds; otherwise the register file is unchanged
  (the 32-bit zero-extension branch of `x86_cmovcc` is not taken at size 8).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.AluReg

variable [SailChoice]

set_option maxRecDepth 4000 in
/-- The two-byte cmovcc opcodes 0x40..0x4F, for a symbolic opcode. -/
theorem dispatch_cmovcc (pm sr tr pf mp rex op modrm sib) (h1 : 0x40 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x4F) :
    two_byte_opcode_execute pm sr tr pf mp rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_cmovcc pm sr tr pf rex op modrm sib) := by
  have : op = 0x40#8 ∨ op = 0x41#8 ∨ op = 0x42#8 ∨ op = 0x43#8 ∨ op = 0x44#8 ∨ op = 0x45#8 ∨
      op = 0x46#8 ∨ op = 0x47#8 ∨ op = 0x48#8 ∨ op = 0x49#8 ∨ op = 0x4A#8 ∨ op = 0x4B#8 ∨
      op = 0x4C#8 ∨ op = 0x4D#8 ∨ op = 0x4E#8 ∨ op = 0x4F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

omit [SailChoice] in
theorem cmov_op_facts {op : BitVec 8} (h1 : 0x40 ≤ op.toNat) (h2 : op.toNat ≤ 0x4F)
    (pn : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op (pfOf 15#8 pn)) op = true ∧
    0x80 ≤ (op + 0x40#8).toNat ∧ (op + 0x40#8).toNat ≤ 0x8F ∧
    (op + 0x40#8) &&& 0x0F#8 = op &&& 0x0F#8 ∧ (op + 0x40#8).setWidth 4 = op.setWidth 4 ∧
    (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = false := by
  have : op = 0x40#8 ∨ op = 0x41#8 ∨ op = 0x42#8 ∨ op = 0x43#8 ∨ op = 0x44#8 ∨ op = 0x45#8 ∨
      op = 0x46#8 ∨ op = 0x47#8 ∨ op = 0x48#8 ∨ op = 0x49#8 ∨ op = 0x4A#8 ∨ op = 0x4B#8 ∨
      op = 0x4C#8 ∨ op = 0x4D#8 ∨ op = 0x4E#8 ∨ op = 0x4F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> revert pn <;> decide

/-- The cmovcc condition is `ccHolds` of the opcode's low nibble. -/
theorem cmov_cond_run (op : BitVec 8) (ho1 : 0x40 ≤ op.toNat) (ho2 : op.toNat ≤ 0x4F)
    {σ : XState} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    (jcc_cmovcc_setcc_spec op).run σ = .ok (ccHolds (op.setWidth 4) f) σ := by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := cmov_op_facts ho1 ho2 0
  rw [cond_spec_lowNibble h3.symm, jcc_cond_run _ h1 h2 hf, h4]

/-- `REX.W 0F 40+cc /r` with a register source (mod = 11), after the one-byte stage. -/
theorem cmov_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 2 ≤ 15)
    (hc : ∀ k ≤ L + 2, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex op modrm : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (ho1 : 0x40 ≤ op.toNat) (ho2 : op.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hw : logbitp_bits 3 rex = true) {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some v)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ = .ok ()
      { σ with
        regs := (if ccHolds (op.setWidth 4) fl then
            gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) v
          else σ.regs).insert .rip (pc + BitVec.ofNat 64 (L + 2)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  obtain ⟨hmp, -, -, -, -, hcr⟩ := cmov_op_facts ho1 ho2 pn
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hlog := h.log_register_writes
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hcr, hns, show L + 1 + 1 = L + 2 by omega,
    dispatch_cmovcc _ _ _ _ _ _ _ _ _ ho1 ho2, pfOf_lck, x86_cmovcc, hmod,
    select_operand_size_rexw hw, select_segment_register_pfOf,
    operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have hz : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend v 512) 64 = v := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, check_instruction_length_ok (L + 2) hL hc0 hcL2, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, cmov_cond_run op ho1 ho2 hf]
  cases hcc : ccHolds (op.setWidth 4) fl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact write_iptr_run hcL2 hlog
  · simp only [↓reduceIte, ev, write_rgfi_size8_run _ _ _ hlog, run_bind]
    exact write_iptr_run hcL2
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model.AluReg
