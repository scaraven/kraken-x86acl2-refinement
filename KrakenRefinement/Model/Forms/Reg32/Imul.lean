import KrakenRefinement.Model.Forms.AluReg.Imul
import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.MovImm

/-!
# Batch `Reg32` (EXTEND-ABC A-16), model side: `imul` at operand size 4 and with an immediate

* `imul_spec_4_eq`: at operand size 4 the model's product low half is the 32-bit product, and its
  CF/OF bit is set exactly when the signed product does not fit in 32 bits (the 32-bit twin of
  `imul_spec_8_eq`);
* `imul32_exec_run`: `[REX] 0F AF /r` (no REX.W, mod = 11) after the one-byte stage, the 32-bit
  twin of `imul_exec_run`: the destination gets the zero-extended product, CF = OF = the overflow
  bit, PF AF ZF SF four undefined draws;
* `dispatch_imulRmi`, `imul_rmi64_exec_run`, `imul_rmi32_exec_run`: `[REX] 69 /r id` and
  `[REX] 6B /r ib` (`x86_imul_op_en_rmi`, mod = 11) after decode (`L` bytes up to and including
  the ModRM byte), at operand size 8 (REX.W) and 4: the destination (ModRM `reg`) gets the product
  of the source (ModRM `rm`) and the immediate (read at `pc + L`, sign-extended), with the same
  flags as above.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Model.Reg32

theorem ofInt_mul_toInt32 (x y : BitVec 32) : BitVec.ofInt 32 (x.toInt * y.toInt) = x * y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem extract_ofInt64 (i : Int) : (BitVec.ofInt 64 i).extractLsb 31 0 = BitVec.ofInt 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb, BitVec.toNat_ofInt]
  omega

theorem mul_toInt_bound32 (x y : BitVec 32) :
    -(2 ^ 63 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ 63 := by
  have hx1 := BitVec.toInt_lt (x := x); have hx2 := BitVec.le_toInt (x := x)
  have hy1 := BitVec.toInt_lt (x := y); have hy2 := BitVec.le_toInt (x := y)
  have ha : x.toInt.natAbs ≤ 2 ^ 31 := by simp at hx1 hx2; omega
  have hb : y.toInt.natAbs ≤ 2 ^ 31 := by simp at hy1 hy2; omega
  have hab : (x.toInt * y.toInt).natAbs ≤ 2 ^ 62 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)
  omega

theorem imul_spec_4_eq (x y : BitVec 64) : ∃ h p, imul_spec 4 x y =
    (h, (x.setWidth 32 * y.setWidth 32).setWidth 64, p,
      bool_to_bits ((x.setWidth 32 * y.setWidth 32).toInt !=
        (x.setWidth 32).toInt * (y.setWidth 32).toInt)) := by
  simp only [imul_spec, imul_spec_32, Sail.BitVec.extractLsb, Sail.BitVec.signExtend,
    bits_of_int_eq, Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [BitVec.truncate_eq_setWidth]
  generalize x.setWidth 32 = X
  generalize y.setWidth 32 = Y
  refine ⟨BitVec.setWidth 64 (BitVec.extractLsb 63 32 (BitVec.ofInt 64 (X.toInt * Y.toInt))),
    BitVec.setWidth 128 (BitVec.ofInt 64 (X.toInt * Y.toInt)), ?_⟩
  have e : BitVec.extractLsb 31 0 (BitVec.ofInt 64 (X.toInt * Y.toInt)) = X * Y := by
    rw [extract_ofInt64, ofInt_mul_toInt32]
  rw [e]
  obtain ⟨h1, h2⟩ := mul_toInt_bound32 X Y
  have : (BitVec.signExtend 64 (X * Y) == BitVec.ofInt 64 (X.toInt * Y.toInt)) =
      ((X * Y).toInt == X.toInt * Y.toInt) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toInt_inj,
      BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  rw [this]; rfl

variable [SailChoice]

theorem imul32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 2 ≤ 15)
    (hc : ∀ k ≤ L + 2, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex modrm : BitVec 8} (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some 0xAF#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hw : logbitp_bits 3 rex = false) {x y : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some x)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some y)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            ((x.setWidth 32 * y.setWidth 32).setWidth 64)).insert .rflags
              (updFlags fl (bool_to_bits ((x.setWidth 32 * y.setWidth 32).toInt !=
                  (x.setWidth 32).toInt * (y.setWidth 32).toInt)) p a z s
                (bool_to_bits ((x.setWidth 32 * y.setWidth 32).toInt !=
                  (x.setWidth 32).toInt * (y.setWidth 32).toInt)))).insert
          .rip (pc + BitVec.ofNat 64 (L + 2))
        choiceState := cs } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  have hmp := imulAF_modrm pn
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hlog := h.log_register_writes
  obtain ⟨hi, pr, he⟩ :=
    imul_spec_4_eq ((x.setWidth 32).setWidth 64) ((y.setWidth 32).setWidth 64)
  have e32 : ∀ v : BitVec 64, ((v.setWidth 32).setWidth 64).setWidth 32 = v.setWidth 32 := by
    intro v; apply BitVec.eq_of_toNat_eq; simp
  simp only [e32] at he
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, Bool.or_false, hns,
    show L + 1 + 1 = L + 2 by omega,
    dispatch_imulAF, pfOf_lck, x86_imul_op_en_rm, hmod,
    select_operand_size_norexw hw (pfOf_opr _ pn), select_segment_register_pfOf,
    operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have hz : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((x.setWidth 32).setWidth 64) 512) 64 =
      (x.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, check_instruction_length_ok (L + 2) hL hc0 hcL2, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size4_run, hdst, ev, show Int.toNat 4 = 4 from rfl, he,
    write_rgfi_size4_run _ _ _ hlog]
  have e64 : ((x.setWidth 32 * y.setWidth 32).setWidth 64).setWidth 32 =
      x.setWidth 32 * y.setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [e64, readReg_run' .rflags]
  simp only [get?_gprSet_of_not_gpr (k := .rflags) _ _ _ (by intro q; cases q <;> decide), hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcL2 (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

set_option maxRecDepth 4000 in
theorem dispatch_imulRmi (pm sr tr pf rex op modrm sib) (h : op = 0x69#8 ∨ op = 0x6B#8) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_imul_op_en_rmi pm sr tr pf rex op modrm sib) := by
  rcases h with rfl | rfl <;> rfl

theorem imul_rmi64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L isz : Nat)
    (hisz4 : isz ≤ 4) (hisz1 : 1 ≤ isz) (hL : L + isz ≤ 15)
    (hc : ∀ k ≤ L + isz, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = true)
    (hop : op = 0x69#8 ∨ op = 0x6B#8)
    (hisz : (if (op == 0x6B#8) = true then (1 : Int) else if ((8 : Int) == 2) = true then 2
      else 4) = (isz : Int))
    (hmod : _get_modr_m_mod modrm = 3#2)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (8 *i (isz : Int))
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {x b : BitVec 64} (hb : bits_of_int (loghead_int (8 *i 8) z) 64 = b)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some x) :
    ∃ (p a zz s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf op pn) rex op modrm 0#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            (x * b)).insert .rflags
              (updFlags fl (bool_to_bits ((x * b).toInt != x.toInt * b.toInt)) p a zz s
                (bool_to_bits ((x * b).toInt != x.toInt * b.toInt)))).insert
          .rip (pc + BitVec.ofNat 64 (L + isz))
        choiceState := cs } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hlog := h.log_register_writes
  obtain ⟨hi, pr, he⟩ := imul_spec_8_eq x b
  rw [dispatch_imulRmi _ _ _ _ _ _ _ _ hop]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_imul_op_en_rmi, select_operand_size_rexw hw, hisz, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  simp only [Nat.add_zero, show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hcL, Int.toNat_natCast, hread, hz, bits_of_int_natCast,
    add_to_iptr_off σ pc L isz hcL (by omega) (hc _ (Nat.le_refl _)),
    check_instruction_length_ok (L + isz) hL hc0 (hc _ (Nat.le_refl _)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hb]
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 512) 64 = x := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [ev, show Int.toNat 8 = 8 from rfl, he, write_rgfi_size8_run _ _ _ hlog]
  rw [readReg_run' .rflags]
  simp only [get?_gprSet_of_not_gpr (k := .rflags) _ _ _ (by intro q; cases q <;> decide), hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run (hc _ (Nat.le_refl _)) (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

theorem imul_rmi32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L isz : Nat)
    (hisz4 : isz ≤ 4) (hisz1 : 1 ≤ isz) (hL : L + isz ≤ 15)
    (hc : ∀ k ≤ L + isz, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hop : op = 0x69#8 ∨ op = 0x6B#8)
    (hisz : (if (op == 0x6B#8) = true then (1 : Int) else if ((4 : Int) == 2) = true then 2
      else 4) = (isz : Int))
    (hmod : _get_modr_m_mod modrm = 3#2)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (8 *i (isz : Int))
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {x : BitVec 64} {b : BitVec 32} (hb : bits_of_int (loghead_int (8 *i 4) z) 64 = b.setWidth 64)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some x) :
    ∃ (p a zz s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf op pn) rex op modrm 0#8).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
            ((x.setWidth 32 * b).setWidth 64)).insert .rflags
              (updFlags fl
                (bool_to_bits ((x.setWidth 32 * b).toInt != (x.setWidth 32).toInt * b.toInt))
                p a zz s
                (bool_to_bits ((x.setWidth 32 * b).toInt != (x.setWidth 32).toInt * b.toInt)))
            ).insert
          .rip (pc + BitVec.ofNat 64 (L + isz))
        choiceState := cs } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hlog := h.log_register_writes
  obtain ⟨hi, pr, he⟩ := imul_spec_4_eq ((x.setWidth 32).setWidth 64) (b.setWidth 64)
  have e32 : ((x.setWidth 32).setWidth 64).setWidth 32 = x.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have eb : (b.setWidth 64).setWidth 32 = b := by apply BitVec.eq_of_toNat_eq; simp
  rw [e32, eb] at he
  rw [dispatch_imulRmi _ _ _ _ _ _ _ _ hop]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_imul_op_en_rmi, select_operand_size_norexw hw (pfOf_opr op pn), hisz,
    select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  simp only [Nat.add_zero, show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hcL, Int.toNat_natCast, hread, hz, bits_of_int_natCast,
    add_to_iptr_off σ pc L isz hcL (by omega) (hc _ (Nat.le_refl _)),
    check_instruction_length_ok (L + isz) hL hc0 (hc _ (Nat.le_refl _)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hb]
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((x.setWidth 32).setWidth 64) 512) 64 =
      (x.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [ev, show Int.toNat 4 = 4 from rfl, he, write_rgfi_size4_run _ _ _ hlog]
  have e64 : ((x.setWidth 32 * b).setWidth 64).setWidth 32 = x.setWidth 32 * b := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e64, readReg_run' .rflags]
  simp only [get?_gprSet_of_not_gpr (k := .rflags) _ _ _ (by intro q; cases q <;> decide), hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run (hc _ (Nat.le_refl _)) (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.Reg32
