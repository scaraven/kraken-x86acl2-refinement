import KrakenRefinement.Model.Forms.Shift2.ShxdSpec

/-!
# Stage E3 (`S_shift2`): the `shld`/`shrd` handler on a register

`Model/Forms/AluImm/Shrd.lean` covers `REX.W 0F AD` (`shrd r64, r64, cl`). This file has the
handler `x86_shld_shrd` for the four opcodes `0F A4` (shld imm8), `0F A5` (shld cl), `0F AC`
(shrd imm8), `0F AD` (shrd cl), with `l = true` for shld (`shxdOp l imm`, `shxdSpec l`), on a
register destination (mod = 11), after the one-byte stage (`L` bytes up to and including `0F`,
prefix count `pn`):
* `shxd64_ib_exec_run`, `shxd64_cl_exec_run`: REX.W, the count byte at `pc + L + 2` or `cl`,
  masked to 6 bits; `shxd64_ib_step`, `shxd64_cl_step` from the fetch (`REX.W 0F op ModRM [ib]`);
* `shxd32_ib_exec_run`, `shxd32_cl_exec_run`: no REX.W (any REX or none), operand size 4, the
  count masked to 5 bits, the source read as its low half, the zero-extending write.
The result is never undefined at these widths (the count is below the width), so the handler
writes `result` itself, not a draw.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Shift2

variable [SailChoice]

/-- The opcode byte: `shld` (`l`) or `shrd`, with an imm8 count (`imm`) or `cl`. -/
def shxdOpc (l imm : Bool) : BitVec 8 :=
  if l then (if imm then 0xA4#8 else 0xA5#8) else (if imm then 0xAC#8 else 0xAD#8)

/-- The spec function of `shld` (`l`) or `shrd`. -/
def shxdSpec (l : Bool) (sz : Nat) (a b : BitVec 64) (c : BitVec 6) (f : BitVec 32) :
    SailM (BitVec 64 × Bool × BitVec 32 × BitVec 32) :=
  if l then shld_spec sz a b c f else shrd_spec sz a b c f

set_option maxRecDepth 4000 in
theorem dispatch_shxd (l imm : Bool) (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex (shxdOpc l imm) modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_shld_shrd pm sr tr pf rex (shxdOpc l imm) modrm sib) := by
  cases l <;> cases imm <;> rfl

omit [SailChoice] in
theorem shxd_op_facts (l imm : Bool) (pn : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit (shxdOpc l imm) (pfOf 15#8 pn))
        (shxdOpc l imm) = true := by
  revert pn; cases l <;> cases imm <;> decide

omit [SailChoice] in
theorem bits_toNatInt64 (r : BitVec 64) : bits_of_int (BitVec.toNatInt r) 64 = r := by
  simp [bits_of_int_eq, BitVec.toNatInt]

/-- `REX.W 0F A4/AC /r ib` on a register (mod = 11), after the one-byte stage. -/
theorem shxd64_ib_exec_run (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 3 ≤ 15)
    (hc : ∀ k ≤ L + 3, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm ib : BitVec 8}
    (hw : logbitp_bits 3 rex = true)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some (shxdOpc l true))
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 2))]? = some ib)
    (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 8 a b (ib.setWidth 6) fl).run σ' =
      .ok (res, false, out, undef) σ') :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 3)).setWidth 48)).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  have hcL3 : Canonical (pc + BitVec.ofNat 64 (L + 3)) := hc (L + 3) (by omega)
  have hmp := shxd_op_facts l true pn
  have hd := dispatch_shxd l true
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hz : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  have e6 : Sail.BitVec.truncate (bits_of_int 63 256 &&& Sail.BitVec.zeroExtend ib 256) 6 =
      ib.setWidth 6 := count_mask63 ib
  cases l <;> simp only [shxdOpc, shxdSpec, Bool.false_eq_true, ↓reduceIte] at hb1 hmp hd hspec <;>
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hns, show L + 1 + 1 = L + 2 by omega,
    hd, pfOf_lck, x86_shld_shrd, hmod, select_operand_size_rexw hw,
    check_range_run 2 8 8 (by decide) (by decide), select_segment_register_pfOf, Bool.or_false] <;>
  simp +decide only [operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
    ↓reduceIte] <;>
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, rgfi_size8_run, hsrc,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + 2)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + 2) from hcL2,
    rme_size1_run h hrip hcL2 (fun _ => ib) hb3 1 (by decide),
    add_to_iptr_off σ pc (L + 2) 1 hcL2 (by decide) hcL3, show L + 2 + 1 = L + 3 by omega,
    check_instruction_length_ok (L + 3) hL hc0 hcL3, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, readReg_run hf, hw, trunc_zext_a, e6, rbAcc_one,
    show Int.toNat 8 = 8 from rfl] <;>
  simp only [hspec, bits_toNatInt64, x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl, trunc_mask_res, run_pure,
    Bool.false_eq_true]

/-- `REX.W 0F A5/AD /r` on a register (mod = 11), after the one-byte stage: count `cl`. -/
theorem shxd64_cl_exec_run (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 2 ≤ 15)
    (hc : ∀ k ≤ L + 2, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm : BitVec 8}
    (hw : logbitp_bits 3 rex = true)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some (shxdOpc l false))
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 8 a b (c.setWidth 6) fl).run σ' = .ok (res, false, out, undef) σ') :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 2)).setWidth 48)).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  have hmp := shxd_op_facts l false pn
  have hd := dispatch_shxd l false
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hz : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some c := hcx
  have ec : (c.setWidth 8).setWidth 6 = c.setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  cases l <;> simp only [shxdOpc, shxdSpec, Bool.false_eq_true, ↓reduceIte] at hb1 hmp hd hspec <;>
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hns, show L + 1 + 1 = L + 2 by omega,
    hd, pfOf_lck, x86_shld_shrd, hmod, select_operand_size_rexw hw,
    check_range_run 2 8 8 (by decide) (by decide), select_segment_register_pfOf, Bool.or_false] <;>
  simp +decide only [operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
    ↓reduceIte] <;>
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, rgfi_size8_run, hsrc, rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    check_instruction_length_ok (L + 2) hL hc0 hcL2, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, run_pure, readReg_run hf, hw, trunc_zext_a, count_mask63, ec,
    show Int.toNat 8 = 8 from rfl, hspec, bits_toNatInt64] <;>
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl, trunc_mask_res]

/-- `REX.W 0F A4/AC /r ib` on a register (mod = 11) from the fetch. -/
theorem shxd64_ib_step (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 5, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm ib : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x0F#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some (shxdOpc l true))
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some modrm)
    (hb4 : σ.mem[memKey (pc + BitVec.ofNat 64 4)]? = some ib)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 8 a b (ib.setWidth 6) fl).run σ' =
      .ok (res, false, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 5).setWidth 48)).run σ := by
  rw [fde_rex_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 (by omega) hr2 (by decide)
    (by decide) (by decide) (by decide) (by decide), dispatch_0F]
  exact shxd64_ib_exec_run l h hrip 2 (by decide) hc 1#4 (rexw_facts rex hr1 hr2) hb2 hb3 hb4 hmod
    hf hdst hsrc hspec

/-- `REX.W 0F A5/AD /r` on a register (mod = 11) from the fetch: count `cl`. -/
theorem shxd64_cl_step (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x0F#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some (shxdOpc l false))
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 8 a b (c.setWidth 6) fl).run σ' = .ok (res, false, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 4).setWidth 48)).run σ := by
  rw [fde_rex_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 (by omega) hr2 (by decide)
    (by decide) (by decide) (by decide) (by decide), dispatch_0F]
  exact shxd64_cl_exec_run l h hrip 2 (by decide) hc 1#4 (rexw_facts rex hr1 hr2) hb2 hb3 hmod hf
    hdst hsrc hcx hspec

/-- `0F A4/AC /r ib` without REX.W on a register (mod = 11), after the one-byte stage. -/
theorem shxd32_ib_exec_run (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 3 ≤ 15)
    (hc : ∀ k ≤ L + 3, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm ib : BitVec 8}
    (hw : logbitp_bits 3 rex = false)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some (shxdOpc l true))
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 2))]? = some ib)
    (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 4 ((a.setWidth 32).setWidth 64) ((b.setWidth 32).setWidth 64)
      ((ib.setWidth 5).setWidth 6) fl).run σ' = .ok (res, false, out, undef) σ') :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 3)).setWidth 48)).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  have hcL3 : Canonical (pc + BitVec.ofNat 64 (L + 3)) := hc (L + 3) (by omega)
  have hmp := shxd_op_facts l true pn
  have hd := dispatch_shxd l true
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hz : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  cases l <;> simp only [shxdOpc, shxdSpec, Bool.false_eq_true, ↓reduceIte] at hb1 hmp hd hspec <;>
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hns, show L + 1 + 1 = L + 2 by omega,
    hd, pfOf_lck, x86_shld_shrd, hmod, select_operand_size_norexw hw (pfOf_opr _ _),
    check_range_run 2 8 4 (by decide) (by decide), select_segment_register_pfOf, Bool.or_false] <;>
  simp +decide only [operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
    ↓reduceIte] <;>
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, rgfi_size4_run, hsrc,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + 2)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + 2) from hcL2,
    rme_size1_run h hrip hcL2 (fun _ => ib) hb3 1 (by decide),
    add_to_iptr_off σ pc (L + 2) 1 hcL2 (by decide) hcL3, show L + 2 + 1 = L + 3 by omega,
    check_instruction_length_ok (L + 3) hL hc0 hcL3, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, readReg_run hf, hw, trunc_zext_a32, count_mask31, rbAcc_one,
    show Int.toNat 4 = 4 from rfl] <;>
  simp only [hspec, bits_toNatInt64, x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl, run_pure, Bool.false_eq_true, write_rgfi_size4_eq8]

/-- `0F A5/AD /r` without REX.W on a register (mod = 11), after the one-byte stage: count `cl`. -/
theorem shxd32_cl_exec_run (l : Bool) {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 2 ≤ 15)
    (hc : ∀ k ≤ L + 2, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm : BitVec 8}
    (hw : logbitp_bits 3 rex = false)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some (shxdOpc l false))
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shxdSpec l 4 ((a.setWidth 32).setWidth 64) ((b.setWidth 32).setWidth 64)
      ((c.setWidth 5).setWidth 6) fl).run σ' = .ok (res, false, out, undef) σ') :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 2)).setWidth 48)).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  have hmp := shxd_op_facts l false pn
  have hd := dispatch_shxd l false
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hz : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some c := hcx
  have ec : ((c.setWidth 8).setWidth 5).setWidth 6 = (c.setWidth 5).setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  cases l <;> simp only [shxdOpc, shxdSpec, Bool.false_eq_true, ↓reduceIte] at hb1 hmp hd hspec <;>
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hns, show L + 1 + 1 = L + 2 by omega,
    hd, pfOf_lck, x86_shld_shrd, hmod, select_operand_size_norexw hw (pfOf_opr _ _),
    check_range_run 2 8 4 (by decide) (by decide), select_segment_register_pfOf, Bool.or_false] <;>
  simp +decide only [operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hdst,
    ↓reduceIte] <;>
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, rgfi_size4_run, hsrc, rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    check_instruction_length_ok (L + 2) hL hc0 hcL2, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, run_pure, readReg_run hf, hw, trunc_zext_a32, count_mask31, ec,
    show Int.toNat 4 = 4 from rfl, hspec, bits_toNatInt64] <;>
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((4 : Nat) : Int) = 4 from rfl, write_rgfi_size4_eq8]

end KrakenRefinement.Model.Shift2
