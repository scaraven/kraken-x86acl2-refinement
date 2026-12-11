import KrakenRefinement.Model.Lib.AddrAny
import KrakenRefinement.Programs3a20.MovMI32.Model
import KrakenRefinement.Model.Forms.NarrowMem.Alu8
import KrakenRefinement.Model.Forms.MemSrc.ImulRmi

/-!
# Stage S7 library (model side): memory forms with an immediate, for every operand

The model passes the immediate's length `K` to `x86_effective_addr`; it matters only for a
rip-relative operand, whose address is relative to the end of the instruction. The run lemmas
of `Model/Forms/NarrowMem/MovMI.lean`, `Programs3a20/MovMI32/Model.lean` and
`Model/Forms/NarrowMem/Alu8.lean` take a base-register operand (`hnr`) and the effective address
at `0#3`; the `_k` versions here take the effective address at `bits_of_int K 3` and no `hnr`,
with the same proofs. `operand_mem_run_k` is `operand_mem_run_nib` (`MemSrc/ImulRmi.lean`) in
the same way.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Programs3a20.MovMI32
open KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.AddrAny

variable [SailChoice]

/-- `operand_mem_run` at the immediate length `k`, for every memory operand. -/
theorem operand_mem_run_k {σ : XState} (h : UserMode64 σ) (rms seg : Nat) (ac : Bool)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (k : BitVec 3) {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit false tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib k).run σ = .ok (ea, (n : Int)) σ) {w : BitVec 256}
    (hr : (rme_size .Mode_64bit rms ea seg ":R" false { mem_ptr? := false }).run σ = .ok w σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms ac false seg false tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib k).run σ =
      .ok (Sail.BitVec.zeroExtend w 512, (n : Int), ea) σ := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [x86_operand_from_modr_m_and_sib_bytes, hm3, Bool.false_eq_true, ↓reduceIte, run_bind,
    run_pure, hea, alignment_checking_enabled_p_run h, Bool.and_false, hr]

/-- As `movmi8_exec_run`, for every operand (rip-relative included): the effective address is
taken at the instruction's immediate length.  `C6 /0 ib` with a memory operand: the immediate byte stored at `ea`. -/
theorem movmi8_exec_run_k {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 1 ≤ 15)
    (hc : ∀ k ≤ L + n + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) {rex modrm sib : BitVec 8}
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 0#3) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib (bits_of_int 1 3)).run σ = .ok (ea, (n : Int)) σ)
    (hcea : Canonical ea) (f : Nat → BitVec 8)
    (himm : σ.mem[memKey (pc + BitVec.ofNat 64 (L + n))]? = some (f 0)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xC6#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n + 1)),
               mem := wrN 1 σ.mem ea (rbAcc 1 f 1) } := by
  rw [dispatch_C6_raw]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hcn1 : Canonical (pc + BitVec.ofNat 64 (L + n + 1)) := hc (L + n + 1) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 1 f 1) 256) 128).setWidth 8 =
      rbAcc 1 f 1 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  simp only [hreg, BitVec.reduceBEq, ↓reduceIte, run_bind, hlck, Bool.false_eq_true, run_pure,
    x86_mov_op_en_mi, hm3, select_operand_size, Bool.false_and,
    hea,
    select_segment_register_pf hseg hadr, hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn, show Int.toNat 1 = 1 from rfl,
    rme_size1_run h hrip hcn f himm 1 (by decide), show bits_of_int 1 48 = BitVec.ofNat 48 1 from rfl,
    add_to_iptr_off σ pc (L + n) 1 hcn (by decide) hcn1,
    check_instruction_length_ok (L + n + 1) hLn hc0 hcn1, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, Int.reduceBEq, zeroExtend128_256, wme_size1_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wrN 1 σ.mem ea (rbAcc 1 f 1) }) hcn1
    h.log_register_writes]

/-- As `movmi16_exec_run`, for every operand (rip-relative included): the effective address is
taken at the instruction's immediate length.  `66 [REX] C7 /0 iw` with a memory operand: the immediate word stored at `ea`. -/
theorem movmi16_exec_run_k {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 2 ≤ 15)
    (hc : ∀ k ≤ L + n + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0x66#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 0#3) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib (bits_of_int 2 3)).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 1, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (himm : ∀ k < 2, σ.mem[memKey (pc + BitVec.ofNat 64 (L + n) + BitVec.ofNat 64 k)]? =
      some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xC7#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n + 2)),
               mem := wrN 2 σ.mem ea (rbAcc 2 f 2) } := by
  rw [dispatch_C7_raw]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hcn2 : Canonical (pc + BitVec.ofNat 64 (L + n + 2)) := hc (L + n + 2) (Nat.le_refl _)
  have hci : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 (L + n) + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (L + n + k) (by omega)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 2 f 2) 256) 128).setWidth 16 =
      rbAcc 2 f 2 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  simp only [hreg, BitVec.reduceBEq, ↓reduceIte, run_bind, hlck, Bool.false_eq_true, run_pure,
    x86_mov_op_en_mi, hm3, select_operand_size, in_64bit_mode, hw, hopr, Bool.false_and,
    Bool.not_false, Bool.and_self, Bool.and_false,
    hea,
    select_segment_register_pf hseg hadr, hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn, show Int.toNat 2 = 2 from rfl,
    rme_size2_run h hrip hci f himm 1 (by decide), show bits_of_int 2 48 = BitVec.ofNat 48 2 from rfl,
    add_to_iptr_off σ pc (L + n) 2 hcn (by decide) hcn2,
    check_instruction_length_ok (L + n + 2) hLn hc0 hcn2, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, Int.reduceBEq, zeroExtend128_256, wme_size2_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wrN 2 σ.mem ea (rbAcc 2 f 2) }) hcn2
    h.log_register_writes]

/-- As `movmi64_exec_run`, for every operand (rip-relative included): the effective address is
taken at the instruction's immediate length.  `REX.W C7 /0 id` with a memory operand: the immediate dword, sign-extended to 64 bits, stored
at `ea`. -/
theorem movmi64_exec_run_k {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 4 ≤ 15)
    (hc : ∀ k ≤ L + n + 4, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 0#3) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib (bits_of_int 4 3)).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (L + n) + BitVec.ofNat 64 k)]? =
      some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xC7#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n + 4)),
               mem := wr64 σ.mem ea ((rbAcc 4 f 4).signExtend 64) } := by
  rw [dispatch_C7_raw]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hcn4 : Canonical (pc + BitVec.ofNat 64 (L + n + 4)) := hc (L + n + 4) (Nat.le_refl _)
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 (L + n) + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (L + n + k) (by omega)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.signExtend
      (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256) 32) 64) 256) 128).setWidth 64
      = (rbAcc 4 f 4).signExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend, hi]
  simp only [hreg, BitVec.reduceBEq, ↓reduceIte, run_bind, hlck, Bool.false_eq_true, run_pure,
    x86_mov_op_en_mi, hm3, select_operand_size, in_64bit_mode, hw, Bool.and_true,
    Bool.not_false, hea,
    select_segment_register_pf hseg hadr, hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn, show Int.toNat 4 = 4 from rfl,
    rme_size4_run h hrip hci f himm 1 (by decide), show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc (L + n) 4 hcn (by decide) hcn4,
    check_instruction_length_ok (L + n + 4) hLn hc0 hcn4, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, Int.reduceBEq, show Int.toNat 8 = 8 from rfl,
    zeroExtend128_256, wme_size8_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wr64 σ.mem ea ((rbAcc 4 f 4).signExtend 64) }) hcn4
    h.log_register_writes]

/-- As `movmi32_exec_run`, for every operand (rip-relative included): the effective address is
taken at the instruction's immediate length.  `[REX] C7 /0 id` (no REX.W, no `66`) with a memory operand: the immediate dword stored at
`ea`. -/
theorem movmi32_exec_run_k {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 4 ≤ 15)
    (hc : ∀ k ≤ L + n + 4, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (hreg : _get_modr_m_reg modrm = 0#3) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib (bits_of_int 4 3)).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 3, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (L + n) + BitVec.ofNat 64 k)]? =
      some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xC7#8 modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n + 4)),
               mem := wr32 σ.mem ea (rbAcc 4 f 4) } := by
  rw [dispatch_C7_raw]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hcn4 : Canonical (pc + BitVec.ofNat 64 (L + n + 4)) := hc (L + n + 4) (Nat.le_refl _)
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 (L + n) + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (L + n + k) (by omega)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have ev : (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256) 128).setWidth 32 =
      rbAcc 4 f 4 := by
    apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  simp only [hreg, BitVec.reduceBEq, ↓reduceIte, run_bind, hlck, Bool.false_eq_true,
    x86_mov_op_en_mi, hm3, select_operand_size_imm_norexw hw hopr, hw,
    hea,
    select_segment_register_pf hseg hadr, hadr]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn, show Int.toNat 4 = 4 from rfl,
    rme_size4_run h hrip hci f himm 1 (by decide), show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc (L + n) 4 hcn (by decide) hcn4,
    check_instruction_length_ok (L + n + 4) hLn hc0 hcn4, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, Int.reduceBEq, Bool.and_false, zeroExtend128_256,
    wme_size4_run h hrip hcea _ (seg_ok _), ev]
  rw [write_iptr_run (σ := { σ with mem := wr32 σ.mem ea (rbAcc 4 f 4) }) hcn4
    h.log_register_writes]

/-- As `alu_ei_mem8_exec_run`, for every operand (rip-relative included): the effective address is
taken at the instruction's immediate length.  `80 /d ib` with a memory operand, after decode (`L` bytes up to and including ModRM/SIB, then
`d` displacement bytes and the immediate byte): the E-I handler for operation `n` (`hdisp`),
reduced to its last two actions. -/
theorem alu_ei_mem8_exec_run_k {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d + 1 ≤ 15)
    (hc : ∀ k ≤ L + d + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) (n : Nat)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x80#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i n .Mode_64bit sr tr pf rex 0x80#8 modrm sib)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib (bits_of_int 1 3)).run σ = .ok (ea, (d : Int)) σ)
    (hcea : Canonical ea) (g : Nat → BitVec 8) (hm : σ.mem[memKey ea]? = some (g 0))
    (f : Nat → BitVec 8) (hb : σ.mem[memKey (pc + BitVec.ofNat 64 (L + d))]? = some (f 0))
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 1 n ((rbAcc 1 g 1).setWidth 64)
      ((BitVec.ofInt 8 (rbAcc 1 f 1).toInt).setWidth 64) fl).run σ' = .ok (r, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x80#8 modrm sib).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d + 1)).setWidth 48)).run
        { σ with mem := aluMem8 n σ.mem ea r } := by
  rw [hdisp]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcd : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (by omega)
  have hcd1 : Canonical (pc + BitVec.ofNat 64 (L + d + 1)) := hc (L + d + 1) (Nat.le_refl _)
  simp only [run_bind, x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i]
  simp only [BitVec.reduceBEq, Bool.true_or, select_operand_size, ↓reduceIte,
    run_pure, check_range_run 1 4 1 (by omega) (by omega), select_segment_register_pf hseg hadr,
    hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true,
    ↓reduceIte, hea, run_pure,
    alignment_checking_enabled_p_run h, Bool.and_false, show Int.toNat 1 = 1 from rfl,
    rme_size1_run h hrip hcea g hm _ (seg_ok _)]
  have hz : ∀ σ', (binary_logext (ash_left_int 1 3)
      (BitVec.toNatInt
        (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 1 f 1) 256) 32))).run σ' =
      .ok (rbAcc 1 f 1).toInt σ' := logext8 _
  rw [bits_of_int_natCast, add_to_iptr_off σ pc L d hcL (by omega) hcd]
  simp only [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + d)).setWidth 48) 64 =
    pc + BitVec.ofNat 64 (L + d) from hcd,
    rme_size1_run h hrip hcd f hb 1 (by decide) _ _ _, hz,
    show bits_of_int 1 48 = BitVec.ofNat 48 1 from rfl,
    add_to_iptr_off σ pc (L + d) 1 hcd (by decide) hcd1, truncate_signExtend_49,
    check_instruction_length_ok (L + d + 1) hL hc0 hcd1,
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hf]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 1 g 1) 256)
      512) 64 = (rbAcc 1 g 1).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, bits_loghead8, hspec]
  unfold aluMem8
  cases hw7 : (n == 8 || n == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, x86_operand_to_reg_mem, hm3,
      alignment_checking_enabled_p_run h, Bool.and_false,
      run_bind, run_pure, zeroExtend128_256, wme_size1_run h hrip hcea _ (seg_ok _)]
    have e5 : (Sail.BitVec.zeroExtend r 128).setWidth 8 = r.setWidth 8 := by
      apply BitVec.eq_of_toNat_eq
      simp [Sail.BitVec.zeroExtend]
    rw [e5]
  · simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model.AddrAny
