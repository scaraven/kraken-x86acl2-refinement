import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Forms.AluImm.Acc
import KrakenRefinement.Model.Forms.AluImm.AluSpec8
import KrakenRefinement.Model.Forms.AluImm.Rr08
import KrakenRefinement.Model.Forms.AluImm.Unary

/-!
# Stage C2 (B2 `AluImm`): the E-I handler and the accumulator form at operand size 1

* `dispatch_80_raw`: opcode `80` is group 1 (`grp1Chain`), like `81`/`83`.
* `alu_ei_r8_exec_run`: `[REX] 80 /d ib` or `[REX] F6 /0 ib` with mod = 11, after decode (`L`
  bytes up to and including the ModRM byte, any prefix count `pn`), on a low-byte register
  (`rex ≠ 0` or index below 4, the `rr08` low case), reduced to its last two actions; the write
  replaces bits 0..7 (`mergeLow8`).
* `alu_al_i8_run`: `op ib` (`24`, `A8`, no prefix) on `al`, reduced to its last two actions.
* `rflagsMergeAF_logicFlags8`: what `write_user_rflags (logicFlags8 r f) afMask` stores.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_80_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x80#8 modrm sib =
      grp1Chain pm sr tr pf rex 0x80#8 modrm sib := rfl

theorem operand_rm_reg1_run (sz1 : Nat) (hs : sz1 = 1) (ac mp : Bool) (seg : Nat) (p4 : Bool)
    (rip : BitVec 48) (rex : BitVec 8) (rm : BitVec 3) (sib : BitVec 8) (k : BitVec 3)
    {σ : XState} (hi : rex ≠ 0#8 ∨ (reg_index rm rex 0#2).toNat < 4)
    {a : BitVec 64} (ha : gprGet? σ.regs (regOfIdx (reg_index rm rex 0#2)) = some a) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 sz1 ac mp seg p4 rip rex rm 3#2 sib
        k).run σ =
      .ok (Sail.BitVec.zeroExtend ((a.setWidth 8).setWidth 64) 512, 0, 0#64) σ := by
  subst hs
  simp only [x86_operand_from_modr_m_and_sib_bytes, BitVec.reduceBEq, ↓reduceIte, run_bind,
    run_pure, show ((1 : Nat) : Int) = 1 from rfl, rgfi_size1_low_run _ _ σ hi, ha]

omit [SailChoice] in
/-- The model's 8-bit truncation of the sign-extended immediate, zero-extended to 64 bits. -/
theorem bits_loghead8 (z : Int) :
    bits_of_int (loghead_int (ash_left_int 1 3) z) 64 = (BitVec.ofInt 8 z).setWidth 64 := by
  rw [show ash_left_int 1 3 = 8 from rfl, bits_of_int_eq]
  simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

/-- The register file after the 8-bit E-I operation `n` wrote `r` into the low byte of `d`
(nothing for `cmp`, `test`). -/
def aluWrite8 (n : Nat) (R : Std.ExtDHashMap Register RegisterType) (d : Reg64)
    (old r : BitVec 64) : Std.ExtDHashMap Register RegisterType :=
  if (n == 8 || n == 7) = true then R else gprSet R d (mergeLow8 old (r.setWidth 8))

/-- The E-I handler at operand size 1 with mod = 11 on a low-byte register, after decode,
reduced to its last two actions. -/
theorem alu_ei_r8_exec_run {σ : XState} (h : UserMode64 σ) {pc rp : BitVec 64}
    (hrip : σ.regs.get? .rip = some rp) (L : Nat)
    (hL : L + 1 ≤ 15) (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8} (pn : BitVec 4) (hmod : _get_modr_m_mod modrm = 3#2)
    (hebyte : ((op == 0x80#8) || ((op == 0x82#8) || (op == 0xF6#8))) = true)
    (hibyte : ((op == 0x80#8) || ((op == 0x82#8) || ((op == 0x83#8) || (op == 0xF6#8)))) = true)
    (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op pn) rex op modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr (pfOf op pn) rex op
        modrm 0#8)
    (f : Nat → BitVec 8) (hb : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some (f 0))
    {a : BitVec 64} {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat < 4)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 1 n ((a.setWidth 8).setWidth 64)
      ((BitVec.ofInt 8 (rbAcc 1 f 1).toInt).setWidth 64) fl).run σ' = .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf op pn) rex op modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48)).run
        { σ with
          regs := aluWrite8 n σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) a r } :=
    by
  rw [hdisp]
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i]
  simp only [hebyte, hibyte, select_operand_size, ↓reduceIte, run_pure,
    check_range_run 1 4 1 (by omega) (by omega), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg1_run (Int.toNat 1) rfl _ _ _ _ _ _ _ _ _ hi hdst,
      BitVec.reduceBEq]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hz : ∀ σ', (binary_logext (ash_left_int 1 3)
      (BitVec.toNatInt
        (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 1 f 1) 256) 32))).run σ' =
      .ok (rbAcc 1 f 1).toInt σ' := logext8 _
  simp only [Nat.add_zero, show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hc L (by omega), show Int.toNat 1 = 1 from rfl,
    rme_size1_run h hrip (hc L (by omega)) f hb 1 (by decide) _ _ _, hz,
    show bits_of_int 1 48 = BitVec.ofNat 48 1 from rfl,
    add_to_iptr_off σ pc L 1 (hc L (by omega)) (by decide) (hc _ (Nat.le_refl _)),
    truncate_signExtend_49,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) (hc _ (Nat.le_refl _)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 8).setWidth 64) 512) 64 =
      (a.setWidth 8).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog := h.log_register_writes
  simp only [e3, bits_loghead8, hspec]
  unfold aluWrite8
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, BitVec.reduceBEq,
      show ((1 : Nat) : Int) = 1 from rfl]
    have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
      simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
    simp only [e5, write_rgfi_size1_run _ _ _ hlog hi hdst, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

/-- `op ib` with `op` a byte accumulator opcode (`24`, `A8`) and no prefix: `al := al ∘ imm8`,
reduced to its last two actions. -/
theorem alu_al_i8_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op) (hop : IsAcc op)
    (hbyte : (0x00#8 == (0x01#8 &&& op)) = true)
    (f : Nat → BitVec 8) (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some (f 0))
    {a : BitVec 64} (hrax : gprGet? σ.regs .rax = some a)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 1 (accNum op) ((a.setWidth 8).setWidth 64)
      ((rbAcc 1 f 1).setWidth 64) fl).run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 2).setWidth 48)).run
        { σ with regs := aluWrite8 (accNum op) σ.regs .rax a r } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := acc_op_facts hop
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc1 : Canonical (pc + BitVec.ofNat 64 1) := hc 1 (by omega)
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hcode hnrex hvex hevex hmp,
    dispatch_acc' _ _ _ _ _ hop]
  simp only [x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i, run_bind, hbyte]
  simp only [select_operand_size, ↓reduceIte, run_pure, Bool.not_true, Bool.false_and,
    Bool.false_eq_true]
  have hr0 : gprGet? σ.regs (regOfIdx 0x0#4) = some a := hrax
  simp only [rgfi_size1_low_run 0x0#4 0#8 σ (.inr (by decide)), hr0,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 1).setWidth 48) 64 =
      pc + BitVec.ofNat 64 1 from hc1, show Int.toNat 1 = 1 from rfl,
    rme_size1_run h hrip hc1 f hb1 1 (by decide) _ _ _, run_bind,
    show bits_of_int 1 48 = BitVec.ofNat 48 1 from rfl,
    add_to_iptr_off σ pc 1 1 hc1 (by decide) (hc 2 (by omega)), Nat.reduceAdd,
    truncate_signExtend_49,
    check_instruction_length_ok 2 (by omega) hc0 (hc 2 (by omega)), is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf]
  have e3 : Sail.BitVec.zeroExtend (Sail.BitVec.truncate
      (Sail.BitVec.zeroExtend (rbAcc 1 f 1) 256) 32) 64 = (rbAcc 1 f 1).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, hspec]
  have hlog := h.log_register_writes
  unfold aluWrite8
  cases hw7 : (accNum op == 8 || accNum op == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte,
      write_rgfi_size1_run _ _ _ hlog (.inr (by decide)) hr0, run_bind]
    rfl
  · simp only [↓reduceIte]
    rw [run_bind]

omit [SailChoice] in
/-- What `write_user_rflags (logicFlags8 r f) afMask` stores, with AF := `c`. -/
theorem rflagsMergeAF_logicFlags8 (r : BitVec 8) (f : BitVec 32) (c : BitVec 1) :
    rflagsMergeAF f (logicFlags8 r f) c = updFlags f 0#1
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) c (bool_to_bits (r == 0))
      (bool_to_bits r.msb) 0#1 := by
  simp only [rflagsMergeAF, logicFlags8, updFlags, _get_rflagsbits_cf, _get_rflagsbits_pf,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, _update_rflagsbits_cf,
    _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf,
    _update_rflagsbits_of]
  simp (disch := decide) only [extract_update_ne, extract_update_same]

/-- `and` (3) and `test` (7) at operand size 1, on 64-bit register values. -/
theorem gpr_and_spec_size1_run (n : Nat) (hn : n = 3 ∨ n = 7) (x y : BitVec 64) (f : BitVec 32)
    (σ : XState) :
    (gpr_arith_logic_spec 1 n x y f).run σ =
      .ok ((x.setWidth 8 &&& y.setWidth 8).setWidth 64,
        logicFlags8 (x.setWidth 8 &&& y.setWidth 8) f, afMask) σ := by
  rcases hn with rfl | rfl <;>
  · simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_1, run_bind]
    rw [show Sail.BitVec.truncate x 8 = x.setWidth 8 from rfl,
      show Sail.BitVec.truncate y 8 = y.setWidth 8 from rfl, gpr_and_spec_1_run]
    rfl

end KrakenRefinement.Model.AluImm
