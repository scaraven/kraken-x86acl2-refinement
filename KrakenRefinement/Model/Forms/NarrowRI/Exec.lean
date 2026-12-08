import KrakenRefinement.Model.Forms.Narrow.Exec
import KrakenRefinement.Model.Forms.AluImm.Unary

/-!
# Stage E11 (`NarrowRI`), model side: the ALU handlers with an immediate at operand size 1 or 2

* `nalu_ei_exec_run`: the E-I handler (`80 81 83 /d`, and `F6 F7 /0` for `test`) at mod = 11,
  after decode (`L` bytes up to and including the ModRM byte), for any prefix vector without
  segment or address-size override, reduced to its last two actions. The operand size `sz`, the
  immediate size `isz`, the immediate read at `pc + L`, its extension, the register read, the
  spec result and the register write are hypotheses (the register lemmas of stage E8 discharge
  them for the low-byte, high-byte and 16-bit registers).
* `nalu_acc_exec_run`: the accumulator handler (`04+8k`, `05+8k`, `A8`, `A9`) after decode
  (`L` bytes up to and including the opcode), at operand size `sz` without REX.W: the immediate
  of `sz` bytes at `pc + L`, zero-extended, combined with `al`/`ax`.
* `IsAccN`, `accNumN`, `dispatch_accN`: the accumulator opcodes of the seven operations at both
  widths reach the accumulator handler with the model's operation number.
* `logext16`, `bits_loghead16`: the 16-bit sign extension and truncation of the immediate.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Narrow

variable [SailChoice]

theorem nalu_ei_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L isz : Nat)
    (hisz4 : isz ≤ 4) (hisz1 : 1 ≤ isz) (hL : L + isz ≤ 15)
    (hc : ∀ k ≤ L + isz, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit
      ((op == 0x80#8) || ((op == 0x82#8) || (op == 0xF6#8))) rex false pf false false false).run
        σ' = .ok (sz : Int) σ')
    (hisz : ∀ σ', (select_operand_size .Mode_64bit
      ((op == 0x80#8) || ((op == 0x82#8) || ((op == 0x83#8) || (op == 0xF6#8)))) rex true pf
        false false false).run σ' = .ok (isz : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr pf rex op modrm 0#8)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (ash_left_int isz 3)
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {a b : BitVec 64} (hb : bits_of_int (loghead_int (ash_left_int sz 3) z) 64 = b)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      rex).run σ = .ok a σ)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz n a b f).run σ' = .ok (r, out, undef) σ')
    {σW : XState}
    (hw : if (n == 8 || n == 7) = true then σW = σ else
      (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) r
        rex).run σ = .ok () σW) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + isz)).setWidth 48)).run σW := by
  rw [hdisp]
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i, hsz, hisz,
    check_range_run 1 4 isz (by omega) (by omega), select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hdst,
    BitVec.reduceBEq]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hc L (by omega), hread, hz, run_pure,
    bits_of_int_natCast,
    add_to_iptr_off σ pc L isz (hc L (by omega)) (by omega) (hc _ (Nat.le_refl _)),
    truncate_signExtend_49,
    check_instruction_length_ok (L + isz) hL (canonical_of_offsets hc) (hc _ (Nat.le_refl _)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hb]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, hspec]
  cases hw7 : (n == 8 || n == 7)
  · simp only [hw7, Bool.false_eq_true, ↓reduceIte] at hw
    simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, BitVec.reduceBEq]
    have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
      simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
    simp only [e5, hw, run_bind]
  · simp only [hw7, ↓reduceIte] at hw
    subst hw
    simp only [↓reduceIte]
    rw [run_bind]

theorem nalu_acc_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L sz : Nat)
    (hsz1 : 1 ≤ sz) (hsz2 : sz ≤ 2) (hL : L + sz ≤ 15)
    (hc : ∀ k ≤ L + sz, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op : BitVec 8} (hW : logbitp_bits 3 rex = false)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op)) rex true pf
        false false false).run σ' = .ok (sz : Int) σ')
    (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op 0#8 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i n .Mode_64bit sr tr pf rex op 0#8 0#8)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit sz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {a : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : (rgfi_size (bits_of_int (sz : Int) 4) 0x0#4 rex).run σ = .ok a σ)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz n a
      (Sail.BitVec.zeroExtend (Sail.BitVec.truncate imm 32) 64) f).run σ' = .ok (r, out, undef) σ')
    {σW : XState}
    (hw : if (n == 8 || n == 7) = true then σW = σ else
      (write_rgfi_size (bits_of_int (sz : Int) 4) 0x0#4 r rex).run σ = .ok () σW) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op 0#8 0#8).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + sz)).setWidth 48)).run σW := by
  rw [hdisp]
  have h8 : ((sz : Int) == 8) = false := by
    rcases (show sz = 1 ∨ sz = 2 by omega) with rfl | rfl <;> rfl
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i, hsz, hW, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hdst, h8, Bool.and_false]
  simp only [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hc L (by omega), Int.toNat_natCast, hread, run_pure,
    bits_of_int_natCast,
    add_to_iptr_off σ pc L sz (hc L (by omega)) (by omega) (hc _ (Nat.le_refl _)),
    truncate_signExtend_49,
    check_instruction_length_ok (L + sz) hL (canonical_of_offsets hc) (hc _ (Nat.le_refl _)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, hspec]
  cases hw7 : (n == 8 || n == 7)
  · simp only [hw7, Bool.false_eq_true, ↓reduceIte] at hw
    rw [bits_of_int_natCast] at hw
    simp only [Bool.false_eq_true, ↓reduceIte, hw, run_bind]
  · simp only [hw7, ↓reduceIte] at hw
    subst hw
    simp only [↓reduceIte]
    rw [run_bind]

/-- The accumulator opcodes of the seven operations at both widths. -/
def IsAccN (op : BitVec 8) : Prop :=
  op = 0x04#8 ∨ op = 0x05#8 ∨ op = 0x0C#8 ∨ op = 0x0D#8 ∨ op = 0x24#8 ∨ op = 0x25#8 ∨
  op = 0x2C#8 ∨ op = 0x2D#8 ∨ op = 0x34#8 ∨ op = 0x35#8 ∨ op = 0x3C#8 ∨ op = 0x3D#8 ∨
  op = 0xA8#8 ∨ op = 0xA9#8

/-- The model's operation number of an accumulator opcode. -/
def accNumN (op : BitVec 8) : Nat :=
  if op = 0x04#8 ∨ op = 0x05#8 then 0 else if op = 0x0C#8 ∨ op = 0x0D#8 then 1 else
  if op = 0x24#8 ∨ op = 0x25#8 then 3 else if op = 0x2C#8 ∨ op = 0x2D#8 then 4 else
  if op = 0x34#8 ∨ op = 0x35#8 then 5 else if op = 0x3C#8 ∨ op = 0x3D#8 then 8 else 7

set_option maxRecDepth 4000 in
theorem dispatch_accN (sr tr pf rex op modrm sib) (h : IsAccN op)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i (accNumN op) .Mode_64bit sr tr pf rex op
        modrm sib := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, accNumN]

/-- The model's sign extension of an imm16 (`binary_logext 16`) is `toInt`. -/
theorem logext16 (x : BitVec 16) (σ : XState) :
    (binary_logext (ash_left_int ((2 : Nat) : Int) 3)
      (BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 256) 32))).run σ =
      .ok x.toInt σ := by
  have hx := x.isLt
  rw [show ash_left_int ((2 : Nat) : Int) 3 = 16 from rfl]
  simp only [binary_logext, logbitp_int, run_bind, show (0 <b (16 : Int)) = true from rfl,
    show ((16 : Int) - 1 ≥b 0) = true from rfl, assert_true_run, run_pure]
  simp [binary_logapp, loghead_int,
    Sail.get_slice_int, bits_to_bool, BitVec.toNatInt, Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  generalize hb : BitVec.extractLsb' 15 1 (BitVec.ofInt 17 (↑x.toNat % 4294967296)) = b
  have hbn : b.toNat = x.toNat / 32768 % 2 := by
    rw [← hb, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt]
    omega
  have : b = 0#1 ∨ b = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> simp [BitVec.toInt_eq_toNat_cond] at hbn ⊢ <;> split <;> omega

omit [SailChoice] in
/-- The model's 16-bit truncation of the extended immediate, zero-extended to 64 bits. -/
theorem bits_loghead16 (z : Int) :
    bits_of_int (loghead_int (ash_left_int 2 3) z) 64 = (BitVec.ofInt 16 z).setWidth 64 := by
  rw [show ash_left_int 2 3 = 16 from rfl, bits_of_int_eq]
  simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

end KrakenRefinement.Model.Narrow
