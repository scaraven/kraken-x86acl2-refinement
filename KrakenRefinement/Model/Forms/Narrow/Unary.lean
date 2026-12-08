import KrakenRefinement.Model.Forms.Narrow.Exec
import KrakenRefinement.Model.Forms.AluImm.Unary

/-!
# Stage E8 (`Narrow`), model side: `inc dec not neg` on a register at operand size 1 or 2

* `dispatch_incdec`, `dispatch_notneg`: `FE`/`FF` with `/0`, `/1` reach `x86_inc_dec_fe_ff`;
  `F6`/`F7` with `/2`, `/3` reach `x86_not_neg_f6_f7`.
* `nincdec_exec_run`: the `inc`/`dec` handler at mod = 11, after decode, reduced to its last three
  actions: the flags write (the spec's flags with CF kept), the register write, `rip`.
* `nneg_exec_run`, `nnot_exec_run`: the same for `neg` (the `sub` spec on `0 - x`, CF := x ≠ 0)
  and `not` (no flags written).
The operand size, the register read and the spec result are hypotheses, as in `Exec.lean`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Narrow

variable [SailChoice]

theorem dispatch_incdec (sr tr pf rex op modrm sib) (hop : op = 0xFE#8 ∨ op = 0xFF#8)
    (hreg : _get_modr_m_reg modrm = 0#3 ∨ _get_modr_m_reg modrm = 1#3)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_inc_dec_fe_ff .Mode_64bit sr tr pf rex op modrm sib := by
  rcases hop with rfl | rfl
  · rw [dispatch_FE_raw]
    rcases hreg with hr | hr <;> simp [grp4Chain, hr, hlck]
  · rw [dispatch_FF_raw]
    rcases hreg with hr | hr <;> simp [grp5Chain, hr, hlck]

theorem dispatch_notneg (sr tr pf rex op modrm sib) (hop : op = 0xF6#8 ∨ op = 0xF7#8)
    (hreg : _get_modr_m_reg modrm = 2#3 ∨ _get_modr_m_reg modrm = 3#3)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_not_neg_f6_f7 .Mode_64bit sr tr pf rex op modrm sib := by
  rcases hop with rfl | rfl
  · rw [dispatch_F6_raw]
    rcases hreg with hr | hr <;> simp [grp3Chain, hr, hlck]
  · rw [dispatch_F7_raw]
    rcases hreg with hr | hr <;> simp [grp3Chain, hr, hlck]

theorem nincdec_exec_run {σ : XState} (_h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_inc_dec_fe_ff .Mode_64bit sr tr pf rex op modrm 0#8)
    {a : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      rex).run σ = .ok a σ)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz (if _get_modr_m_reg modrm == 0#3 then 0 else 4) a
      1#64 f).run σ' = .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ =
      (do write_user_rflags (_update_rflagsbits_cf out (_get_rflagsbits_cf f)) undef
          write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            r rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [hdisp]
  simp only [run_bind, x86_inc_dec_fe_ff, hsz, select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hdst,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3,
    hspec, x86_operand_to_reg_mem, BitVec.reduceBEq, e5]

theorem nneg_exec_run {σ : XState} (_h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2) (hreg : _get_modr_m_reg modrm = 3#3)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_not_neg_f6_f7 .Mode_64bit sr tr pf rex op modrm 0#8)
    {a : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      rex).run σ = .ok a σ)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec sz 4 0#64 a f).run σ' = .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ =
      (do write_user_rflags (_update_rflagsbits_cf out (if a = 0 then 0#1 else 1#1)) undef
          write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            r rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [hdisp]
  simp only [run_bind, x86_not_neg_f6_f7, hsz, select_segment_register_pf hseg hadr, hmod, hreg]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hdst,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e6 : (0#512 == Sail.BitVec.zeroExtend a 512) = decide (a = 0) := by
    by_cases ha : a = 0
    · subst ha; simp [Sail.BitVec.zeroExtend]
    · have hne : (0#512 == Sail.BitVec.zeroExtend a 512) = false := by
        rw [beq_eq_false_iff_ne]; intro h0; apply ha; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h0
        have := a.isLt
        simp [Sail.BitVec.zeroExtend] at *
        omega
      simp only [hne, Bool.false_eq, decide_eq_false_iff_not]; exact ha
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf, e3,
    hspec, x86_operand_to_reg_mem, BitVec.reduceBEq, e5, e6, decide_eq_true_eq]

theorem nnot_exec_run {σ : XState} {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (0x00#8 == (0x01#8 &&& op))
      rex false pf false false false).run σ' = .ok (sz : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2) (hreg : _get_modr_m_reg modrm = 2#3)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_not_neg_f6_f7 .Mode_64bit sr tr pf rex op modrm 0#8)
    {a : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (hdst : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      rex).run σ = .ok a σ) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ =
      (do write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (sail_mask 64 (trunc sz (Complement.complement (Sail.BitVec.zeroExtend a 512)))) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [hdisp]
  simp only [run_bind, x86_not_neg_f6_f7, hsz, select_segment_register_pf hseg hadr, hmod, hreg]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hdst,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e5 : ∀ r : BitVec 64, Sail.BitVec.truncate (Sail.BitVec.zeroExtend r 128) 64 = r := by
    intro r; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf,
    run_pure, x86_operand_to_reg_mem, BitVec.reduceBEq, e5]

end KrakenRefinement.Model.Narrow
