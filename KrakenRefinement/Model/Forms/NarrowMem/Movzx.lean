import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# B4 `NarrowMem`, model side: `movzx r32, r/m8` and `movzx r32, r/m16` (`0F B6 /r`, `0F B7 /r`)

* `dispatch_B6`, `dispatch_B7`: the two-byte dispatch;
* `operand_reg_run`, `operand_mem_run`: `x86_operand_from_modr_m_and_sib_bytes` for a register
  operand (from any `rgfi_size` run) and a memory operand (from an effective-address run and any
  `rme_size` run);
* `movzx_exec_run`: the handler `x86_movzx` for either opcode, from the operand read `hrd`, at
  operand size 4 (no REX.W, no `66`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.NarrowMem

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_B6 (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xB6#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_movzx pm sr tr pf rex 0xB6#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_B7 (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xB7#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_movzx pm sr tr pf rex 0xB7#8 modrm sib) := rfl

/-- `x86_operand_from_modr_m_and_sib_bytes` on a register operand (mod = 11): the register read
`hr`, no displacement. -/
theorem operand_reg_run {σ : XState} (rms seg : Nat) (ac p4 : Bool) (tr : BitVec 48)
    {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm = 3#2) {w : BitVec 64}
    (hr : (rgfi_size (bits_of_int rms 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) rex).run σ =
      .ok w σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms ac false seg p4 tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
      .ok (Sail.BitVec.zeroExtend w 512, ((0 : Nat) : Int), 0#64) σ := by
  simp only [x86_operand_from_modr_m_and_sib_bytes, hmod3, BitVec.reduceBEq, ↓reduceIte, run_bind,
    run_pure, hr]
  rfl

/-- `x86_operand_from_modr_m_and_sib_bytes` on a memory operand (mod ≠ 11): the effective-address
run `hea`, then the read `hr` at `ea` (alignment checking is off in user mode). -/
theorem operand_mem_run {σ : XState} (h : UserMode64 σ) (rms seg : Nat) (ac : Bool)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit false tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) {w : BitVec 256}
    (hr : (rme_size .Mode_64bit rms ea seg ":R" false { mem_ptr? := false }).run σ = .ok w σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms ac false seg false tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
      .ok (Sail.BitVec.zeroExtend w 512, (n : Int), ea) σ := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [x86_operand_from_modr_m_and_sib_bytes, hm3, Bool.false_eq_true, ↓reduceIte, run_bind,
    run_pure, hea, alignment_checking_enabled_p_run h, Bool.and_false, hr]

/-- `0F B6 /r` / `0F B7 /r` after decode, at operand size 4: the operand read `hrd` (for every
segment the operand can select) consumes `n` displacement bytes and yields `v`; the destination
gets the low 32 bits of `v`, zero-extended. -/
theorem movzx_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat) (hn : n ≤ 4)
    (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false)
    (op : BitVec 8) (rms : Nat) (hrms : (if (op == 0xB6#8) = true then (1 : Int) else 2).toNat = rms)
    {v : BitVec 512} {a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ) :
    (x86_movzx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (((Sail.BitVec.truncate v 64).setWidth 32).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [x86_movzx, run_bind, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    hrms, hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    select_operand_size_norexw hw hopr, write_rgfi_size4_run _ _ _ h.log_register_writes]
  exact write_iptr_run hcn (by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact h.log_register_writes)

end KrakenRefinement.Model.NarrowMem
