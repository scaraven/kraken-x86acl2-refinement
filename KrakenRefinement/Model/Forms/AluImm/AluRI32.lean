import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Forms.AluImm.Acc

/-!
# Stage C2 (B2 `AluImm`): group 1 and the accumulator form at operand size 4

* `alu_ei_r32_exec_run`: `[REX] 81/83 /d imm` with mod = 11 and no REX.W, after decode (`L`
  bytes up to and including the ModRM byte, any prefix count `pn`), reduced to its last two
  actions; the immediate (`isz` bytes) is read at `pc + L`, the write zero-extends
  (`aluWrite32`).
* `alu_eax_i32_exec_run`: `op id` (`05+8k`, no REX.W) after decode at `pc + L`: the accumulator
  handler at operand size 4 (the 32-bit low half of `rax`, the imm32 zero-extended).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The E-I handler at operand size 4 with mod = 11, after decode, reduced to its last two
actions. `hisz` is the immediate size the model selects, `hread` the read of the immediate at
`pc + L`, `hz` its sign extension and `hb` the value the handler passes to the spec. -/
theorem alu_ei_r32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L isz : Nat)
    (hisz4 : isz ≤ 4) (hisz1 : 1 ≤ isz) (hL : L + isz ≤ 15)
    (hc : ∀ k ≤ L + isz, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hebyte : ((op == 0x80#8) || ((op == 0x82#8) || (op == 0xF6#8))) = false)
    (hisz : ∀ σ', (select_operand_size .Mode_64bit
      ((op == 0x80#8) || ((op == 0x82#8) || ((op == 0x83#8) || (op == 0xF6#8)))) rex true
      (pfOf op pn) false false false).run σ' = .ok (isz : Int) σ')
    (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr (pfOf op pn) rex op modrm 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr (pfOf op pn) rex op
        modrm 0#8)
    {imm : BitVec 256}
    (hread : (rme_size .Mode_64bit isz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok imm σ)
    {z : Int} (hz : ∀ σ', (binary_logext (ash_left_int isz 3)
      (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ')
    {a b : BitVec 64} (hb : bits_of_int (loghead_int (ash_left_int 4 3) z) 64 = b)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 n ((a.setWidth 32).setWidth 64) b f).run σ' =
      .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf op pn) rex op modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + isz)).setWidth 48)).run
        { σ with
          regs := aluWrite32 n σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) r } :=
    by
  rw [hdisp]
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i]
  simp only [hebyte, select_operand_size_norexw hw (pfOf_opr op pn), hisz,
    check_range_run 1 4 isz (by omega) (by omega), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hc L (by omega), Int.toNat_natCast, hread, hz, run_pure,
    bits_of_int_natCast,
    add_to_iptr_off σ pc L isz (hc L (by omega)) (by omega) (hc _ (Nat.le_refl _)),
    truncate_signExtend_49,
    check_instruction_length_ok (L + isz) hL (canonical_of_offsets hc) (hc _ (Nat.le_refl _)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hlog := h.log_register_writes
  simp only [e3, hb, show Int.toNat 4 = 4 from rfl, hspec]
  unfold aluWrite32
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, BitVec.reduceBEq,
      show ((4 : Nat) : Int) = 4 from rfl]
    have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
      simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
    simp only [e5, write_rgfi_size4_run _ _ _ hlog, run_bind]
  · simp only [↓reduceIte]
    rw [run_bind]

/-- `op id` with `op` a full-width accumulator opcode and no prefix: `eax := eax ∘ imm32` at
operand size 4, reduced to its last two actions. -/
theorem alu_eax_i32_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 5, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op) (hop : IsAcc op)
    (hbyte : (0x00#8 == (0x01#8 &&& op)) = false)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 1 + BitVec.ofNat 64 k)]? = some (f k))
    {a : BitVec 64} (hrax : gprGet? σ.regs .rax = some a)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 (accNum op) ((a.setWidth 32).setWidth 64)
      ((rbAcc 4 f 4).setWidth 64) fl).run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 5).setWidth 48)).run
        { σ with regs := aluWrite32 (accNum op) σ.regs .rax r } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := acc_op_facts hop
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc1 : Canonical (pc + BitVec.ofNat 64 1) := hc 1 (by omega)
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 1 + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (1 + k) (by omega)
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hcode hnrex hvex hevex hmp,
    dispatch_acc' _ _ _ _ _ hop]
  simp only [x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i, run_bind, hbyte]
  simp only [select_operand_size, in_64bit_mode, pfOf_opr,
    show logbitp_bits 3 0#8 = false by decide,
    Bool.not_false, Bool.and_true, Bool.and_false, ↓reduceIte, run_pure, Bool.false_eq_true,
    Bool.true_and, BitVec.reduceBEq]
  have hr0 : gprGet? σ.regs (regOfIdx 0x0#4) = some a := hrax
  simp only [rgfi_size4_run, hr0,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 1).setWidth 48) 64 =
      pc + BitVec.ofNat 64 1 from hc1, show Int.toNat 4 = 4 from rfl,
    rme_size4_run h hrip hci f himm 1 (by decide), run_bind,
    show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc 1 4 hc1 (by decide) (hc 5 (by omega)), Nat.reduceAdd,
    truncate_signExtend_49,
    check_instruction_length_ok 5 (by omega) hc0 (hc 5 (by omega)), is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf]
  have e3 : Sail.BitVec.zeroExtend (Sail.BitVec.truncate
      (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256) 32) 64 = (rbAcc 4 f 4).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, show ((4 : Int) == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte, hspec]
  have hlog := h.log_register_writes
  unfold aluWrite32
  cases hw7 : (accNum op == 8 || accNum op == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, write_rgfi_size4_run _ _ _ hlog, run_bind]
    rfl
  · simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model.AluImm
