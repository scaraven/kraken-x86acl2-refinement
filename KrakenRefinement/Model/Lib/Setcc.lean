import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.Push
import KrakenRefinement.Model.Forms.Jcc

/-!
# Stage C1 library: 8-bit register writes (low-byte merge) and `setcc r8` (`0F 90+cc /0`)

* `mergeLow8`, `write_rgfi_size1_run`: an operand-size-1 GPR write replaces bits 0..7 of the
  64-bit register and keeps the rest, for the low-byte registers (any REX byte, or an index below
  4 without REX; the ah..bh case of `wr08` is excluded by the hypothesis);
* `dispatch_setcc`, `setcc_op_facts`: the two-byte opcodes `0x90..0x9F`, symbolic;
* `cond_spec_lowNibble`, `setcc_cond_run`: the model's condition depends only on the low nibble,
  so the jcc condition table `ccHolds` (`jcc_cond_run`) serves setcc too;
* `setcc_exec_run`: the two-byte decode and the `x86_setcc` handler at mod = 11, after the
  one-byte stage, for any length `L` and prefix count;
* `setcc_step_plain`, `setcc_step_rex`: the model step of `0F 90+cc /0` and `REX 0F 90+cc /0`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- The model's low-byte merge: bits 0..7 replaced by `b`. -/
def mergeLow8 (old : BitVec 64) (b : BitVec 8) : BitVec 64 := changeSlice_bits old 0 8 b

theorem write_rgfi_size1_run (i : BitVec 4) (v : BitVec 64) (rex : BitVec 8) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) (hi : rex ≠ 0#8 ∨ i.toNat < 4)
    {old : BitVec 64} (hold : gprGet? σ.regs (regOfIdx i) = some old) :
    (write_rgfi_size (bits_of_int 1 4) i v rex).run σ =
      .ok () { σ with regs := gprSet σ.regs (regOfIdx i) (mergeLow8 old (v.setWidth 8)) } := by
  have e : ((BitVec.toNatInt i).toNat : Int) = BitVec.toNatInt i := by simp [BitVec.toNatInt]
  have hc : ((!(rex == 0#8)) || ((BitVec.toNatInt i).toNat <b 4)) = true := by
    rcases hi with hi | hi
    · simp [hi]
    · simp [BitVec.toNatInt, hi]
  simp +decide only [write_rgfi_size, wr08, ↓reduceIte, hc, e, run_bind, rgfi_run, hold]
  rw [write_rgfi_run _ _ hlog]
  have ex : BitVec.extractLsb 63 0 old = old := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp; omega
  simp [mergeLow8, Sail.BitVec.extractLsb, Sail.BitVec.truncate, ex]

set_option maxRecDepth 4000 in
/-- The two-byte setcc opcodes 0x90..0x9F, for a symbolic opcode. -/
theorem dispatch_setcc (pm sr tr pf mp rex op modrm sib) (h1 : 0x90 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x9F) :
    two_byte_opcode_execute pm sr tr pf mp rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_setcc pm sr tr pf rex op modrm sib) := by
  have : op = 0x90#8 ∨ op = 0x91#8 ∨ op = 0x92#8 ∨ op = 0x93#8 ∨ op = 0x94#8 ∨ op = 0x95#8 ∨
      op = 0x96#8 ∨ op = 0x97#8 ∨ op = 0x98#8 ∨ op = 0x99#8 ∨ op = 0x9A#8 ∨ op = 0x9B#8 ∨
      op = 0x9C#8 ∨ op = 0x9D#8 ∨ op = 0x9E#8 ∨ op = 0x9F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

omit [SailChoice] in
theorem setcc_op_facts {op : BitVec 8} (h1 : 0x90 ≤ op.toNat) (h2 : op.toNat ≤ 0x9F) (pn : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op (pfOf 15#8 pn)) op = true ∧
    0x80 ≤ (op - 0x10#8).toNat ∧ (op - 0x10#8).toNat ≤ 0x8F ∧
    (op - 0x10#8) &&& 0x0F#8 = op &&& 0x0F#8 ∧ (op - 0x10#8).setWidth 4 = op.setWidth 4 ∧
    (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = false := by
  have : op = 0x90#8 ∨ op = 0x91#8 ∨ op = 0x92#8 ∨ op = 0x93#8 ∨ op = 0x94#8 ∨ op = 0x95#8 ∨
      op = 0x96#8 ∨ op = 0x97#8 ∨ op = 0x98#8 ∨ op = 0x99#8 ∨ op = 0x9A#8 ∨ op = 0x9B#8 ∨
      op = 0x9C#8 ∨ op = 0x9D#8 ∨ op = 0x9E#8 ∨ op = 0x9F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> revert pn <;> decide

theorem cond_spec_lowNibble {a b : BitVec 8} (h : a &&& 0x0F#8 = b &&& 0x0F#8) :
    jcc_cmovcc_setcc_spec a = jcc_cmovcc_setcc_spec b := by
  unfold jcc_cmovcc_setcc_spec; rw [h]

/-- The setcc condition is `ccHolds` of the opcode's low nibble. -/
theorem setcc_cond_run (op : BitVec 8) (ho1 : 0x90 ≤ op.toNat) (ho2 : op.toNat ≤ 0x9F)
    {σ : XState} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    (jcc_cmovcc_setcc_spec op).run σ = .ok (ccHolds (op.setWidth 4) f) σ := by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := setcc_op_facts ho1 ho2 0
  rw [cond_spec_lowNibble h3.symm, jcc_cond_run _ h1 h2 hf, h4]


/-- The setcc handler on a register (mod = 11), after the one-byte stage (`L` bytes up to and
including `0F`, prefix count `pn`). -/
theorem setcc_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 2 ≤ 15)
    (hc : ∀ k ≤ L + 2, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex op modrm : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (ho1 : 0x90 ≤ op.toNat) (ho2 : op.toNat ≤ 0x9F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat < 4)
    {old : BitVec 64}
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some old)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          (mergeLow8 old (if ccHolds (op.setWidth 4) fl then 1#8 else 0#8))).insert
          .rip (pc + BitVec.ofNat 64 (L + 2)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  obtain ⟨hmp, -, -, -, -, hcr⟩ := setcc_op_facts ho1 ho2 pn
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hlog := h.log_register_writes
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hcr, hns, show L + 1 + 1 = L + 2 by omega,
    dispatch_setcc _ _ _ _ _ _ _ _ _ ho1 ho2, pfOf_lck, x86_setcc, hmod]
  have hz : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, check_instruction_length_ok (L + 2) hL hc0 hcL2, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, setcc_cond_run op ho1 ho2 hf, select_segment_register_pfOf,
    x86_operand_to_reg_mem, BitVec.reduceBEq, show ((1 : Nat) : Int) = 1 from rfl, write_rgfi_size1_run _ _ _ hlog hi hold]
  rw [write_iptr_run hcL2 (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  cases ccHolds (op.setWidth 4) fl <;> rfl


/-- `setcc r8` without REX (`0F 90+cc /0`, mod = 11; the register is al, cl, dl or bl). -/
theorem setcc_step_plain {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {op modrm : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x0F#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (ho1 : 0x90 ≤ op.toNat) (ho2 : op.toNat ≤ 0x9F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hi : (reg_index (_get_modr_m_r_m modrm) 0#8 0#2).toNat < 4) {old : BitVec 64}
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) 0#8 0#2)) = some old)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) 0#8 0#2))
          (mergeLow8 old (if ccHolds (op.setWidth 4) fl then 1#8 else 0#8))).insert
          .rip (pc + BitVec.ofNat 64 3) } := by
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 (by decide) (by decide) (by decide)
    (by decide) (by decide), dispatch_0F]
  exact setcc_exec_run h hrip 1 (by decide) hc 0#4 hb1 hb2 ho1 ho2 hmod (Or.inr hi) hold hf

/-- `setcc r8` with a REX prefix (`40 0F 90+cc /0` for spl..dil, `41 0F 90+cc /0` for
r8b..r15b). -/
theorem setcc_step_rex {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x0F#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some op)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some modrm)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (ho1 : 0x90 ≤ op.toNat) (ho2 : op.toNat ≤ 0x9F) (hmod : _get_modr_m_mod modrm = 3#2)
    {old : BitVec 64}
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some old)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          (mergeLow8 old (if ccHolds (op.setWidth 4) fl then 1#8 else 0#8))).insert
          .rip (pc + BitVec.ofNat 64 4) } := by
  rw [fde_rex_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 hr1 hr2 (by decide)
    (by decide) (by decide) (by decide) (by decide), dispatch_0F]
  have hne : rex ≠ 0#8 := fun e => by subst e; simp at hr1
  exact setcc_exec_run h hrip 2 (by decide) hc 1#4 hb2 hb3 ho1 ho2 hmod (Or.inl hne) hold hf

end KrakenRefinement.Model
