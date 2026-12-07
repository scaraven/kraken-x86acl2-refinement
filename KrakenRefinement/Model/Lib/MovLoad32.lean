import KrakenRefinement.Model.Forms.MovDisp0
import KrakenRefinement.Model.Lib.AluRR32
import KrakenRefinement.Model.Lib.MovImm

/-!
# Stage C1 library: 4-byte loads from memory, and `mov r32, [b + d]` (`[REX] 8B /r`)

* `fde_modrm_sib_run`: one opcode byte, a ModRM byte and a SIB byte, no prefix (the no-REX twin
  of `fde_rex_modrm_sib_run`; every 32-bit and 8-bit memory form with base `rsp` and registers
  below r8);
* `mov_load32_exec_run`: the handler `x86_mov_op_en_rm` at operand size 4 with a memory operand,
  after decode, for any instruction prefix length `L`, prefix count `pn`, REX value without
  REX.W and SIB byte. The memory operand is any `x86_effective_addr` run (`[base + disp]`,
  `[base + index*scale + disp]`, rip-relative), the read is the 4-byte `rme_size4_run`, and the
  register write zero-extends (`write_rgfi_size4_run`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- Opcode, ModRM, SIB, no prefix. -/
theorem fde_modrm_sib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {op modrm sib : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some op)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some modrm)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some sib)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hs : x86_decode_sib_p modrm false = true) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 3).setWidth 48)
        (pfOf op 0#4) 0#8 op modrm sib).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfOf op 0#4, 0#8) σ := by
    rw [get_prefixes, get_prefixes_opcode_run h hrip hb0 hcode hnrex _ (by decide) _ (by decide)]
    rfl
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, pfOf_num,
    pfOf_nxt]
  rw [show (1 + BitVec.toNatInt (0#4) : Int) = ((1 : Nat) : Int) by decide, bits_of_int_natCast,
    add_to_iptr_run σ 1 hc0 (by decide) (hc 1 (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and,
      Bool.or_self,
    run_pure, rme08_fetch_run h hrip (pc + BitVec.ofNat 64 1) hb1,
    add_to_iptr_off σ pc 1 1 (hc 1 (by omega)) (by decide) (hc 2 (by omega)), Nat.reduceAdd,
    select_address_size, pfOf_adr, Mk_modr_m, Mk_sib, Bool.true_and]
  simp only [in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    Int.reduceBEq, hs]
  simp only [run_bind, rme08_fetch_run h hrip (pc + BitVec.ofNat 64 2) hb2,
    add_to_iptr_off σ pc 2 1 (hc 2 (by omega)) (by decide)
        (hc 3 (by omega)), Nat.reduceAdd, run_pure]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + 3#64).setWidth 48)
    (pfOf op 0#4) 0#8 op modrm sib).run σ <;> rfl

/-- `mov r32, m32` (8B /r, operand size 4, mod ≠ 11) after decode: `L` bytes up to and including
the ModRM/SIB bytes, effective address `ea` and displacement length `n` from an
`x86_effective_addr` run. The destination gets the 4 loaded bytes, zero-extended. -/
theorem mov_load32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm sib : BitVec 8} (pn : BitVec 4) (hw : logbitp_bits 3 rex = false)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 3, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 4, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x8B#8 pn) rex 0x8B#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          ((rbAcc 4 f 4).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  rw [dispatch_8B]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_rm]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [select_operand_size_norexw hw (pfOf_opr _ pn), select_segment_register_pfOf,
    pfOf_adr, BitVec.reduceBEq]
  generalize hs : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg : (seg == 4 || seg == 5) = false := by subst hs; split <;> rfl
  have hlog := h.log_register_writes
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    show ((4 : Int)).toNat = 4 from rfl, hea, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, rme_size4_run h hrip hcea f hmem seg hseg]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  generalize hR : gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
      ((rbAcc 4 f 4).setWidth 64) = R
  have ev : gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
      (((Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256)
        512) 64).setWidth 32).setWidth 64) = R := by
    rw [← hR]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hRo : ∀ k, (∀ q, gpr q ≠ k) → R.get? k = σ.regs.get? k := by
    intro k hk; rw [← hR]; exact get?_gprSet_of_not_gpr _ _ _ hk
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, write_rgfi_size4_run _ _ _ hlog, ev]
  have nt : ∀ q, gpr q ≠ .fault_reg ∧ gpr q ≠ .ms_reg ∧ gpr q ≠ .log_register_writes := by
    intro q; cases q <;> decide
  simp only [fault, ms, readReg_run (σ := { σ with regs := R })
      (show R.get? .fault_reg = some false by rw [hRo _ (fun q => (nt q).1)]; exact h.fault_reg),
    readReg_run (σ := { σ with regs := R })
      (show R.get? .ms_reg = some false by rw [hRo _ (fun q => (nt q).2.1)]; exact h.ms_reg),
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact write_iptr_run hcn (by rw [hRo _ (fun q => (nt q).2.2)]; exact hlog)

end KrakenRefinement.Model
