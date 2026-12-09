import KrakenRefinement.Model.Forms.ExtMisc.Movsx
import KrakenRefinement.Model.Forms.ExtMisc.Jmp
import KrakenRefinement.Model.Lib.Addr32

/-!
# Stage S7 pass 3 (address size 32), model side: `movsxd`, `jmp [m]`, `call [m]` after `67`

`movsxd67_exec_run`, `jmp_ff67_exec_run`, `call_ff67_exec_run_pf`: `movsxd_exec_run`
(`Model/Forms/ExtMisc/Movsx.lean`), `jmp_ff_exec_run` and `call_ff_exec_run_pf`
(`Model/Forms/ExtMisc/Jmp.lean`) with `hadr : _get_prefixes_adr pf = 0x67#8`,
`select_segment_register_pf67` and the operand read at `p4 = true` (the same proofs).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Control KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Model.Addr32

namespace KrakenRefinement.Model.AddrAny

variable [SailChoice]

/-- `REX.W 63 /r` after decode (`movsxd r64, r/m32`): the operand read `hrd` at size 4 consumes
`n` displacement bytes and yields `v`; the destination gets the low 32 bits of `v`,
sign-extended to 64. Address size 32 (`67`). -/
theorem movsxd67_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4)
    (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0x67#8) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true) {v : BitVec 512} {a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ) :
    (x86_movsxd .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0x63#8
        modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          ((v.setWidth 32).signExtend 64)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  have hsz : (select_operand_size .Mode_64bit false rex true pf false false false).run σ =
      .ok 4 σ := by simp [select_operand_size, in_64bit_mode, hw]
  simp only [x86_movsxd, run_bind, hsz, select_segment_register_pf67 hseg hadr, hadr,
    BitVec.reduceBEq, show (4 : Int).toNat = 4 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, hw, Int.reduceBEq,
    write_rgfi_size8_run _ _ _ hlog]
  refine (write_iptr_run hcn (by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)).trans ?_
  congr 4
  dsimp only
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,
    BitVec.getLsbD_signExtend]

/-- `FF /4` after decode: the operand run gives the target `tgt` (the low 64 bits of `v`) and
the number `n` of bytes after the ModRM byte; `rip` becomes `tgt`. Address size 32 (`67`). -/
theorem jmp_ff67_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat) (hn : n < 8)
    (hL : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hr : _get_modr_m_reg modrm = 4#3) {v : BitVec 512} {a : BitVec 64}
    (hop : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ)
    {tgt : BitVec 64} (hv : Sail.BitVec.truncate v 64 = tgt) (htgt : Canonical tgt) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xFF#8 modrm sib).run σ = .ok () { σ with regs := σ.regs.insert .rip tgt } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hlog := h.log_register_writes
  rw [dispatch_FF_4 _ _ _ _ _ _ _ hr]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_near_jmp_op_en_m, select_operand_size, in_64bit_mode, Bool.not_true, Bool.and_false,
    check_range_run 2 8 8 (by decide) (by decide), select_segment_register_pf67 hseg hadr, hadr]
  generalize hsg : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg' : (seg == 4 || seg == 5) = false := by subst hsg; split <;> rfl
  have htc := (canonical_iff _).1 htgt
  simp only [show Int.toNat 8 = 8 from rfl, hop seg hseg', hv, zeroExtend_bits_of_int_3 hn,
    add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte]
  simp only [run_bind, canonical_address_p_run, decide_eq_true htc, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rw [show Sail.BitVec.truncate tgt 48 = tgt.setWidth 48 from rfl]
  exact write_iptr_run htgt hlog

/-- `call_ff_exec_run` for any decoded prefix vector without lock, operand-size or segment
override and with the address-size override `67` (the operand read at `p4 = true`). -/
theorem call_ff67_exec_run_pf {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n < 8) (hL : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    (hseg : _get_prefixes_seg pf = 0) (hopr : _get_prefixes_opr pf = 0)
    {rex modrm sib : BitVec 8} (hr : _get_modr_m_reg modrm = 2#3) {v : BitVec 512} {a : BitVec 64}
    (hop : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ)
    {tgt : BitVec 64} (hv : Sail.BitVec.truncate v 64 = tgt) (htgt : Canonical tgt)
    {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xFF#8 modrm sib).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip tgt) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hsp8 : Canonical (sp - 8#64) := canonical_of_offsets hs
  have hlog := h.log_register_writes
  rw [dispatch_FF_2 _ _ _ _ _ _ _ hr]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_call_ff_2_op_en_m, select_operand_size, in_64bit_mode, hopr, Bool.not_true,
    Bool.and_false, check_range_run 2 8 8 (by decide) (by decide),
    select_segment_register_pf67 hseg hadr, hadr]
  generalize hsg : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 ||
          (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg' : (seg == 4 || seg == 5) = false := by subst hsg; split <;> rfl
  have htc := (canonical_iff _).1 htgt
  simp only [show Int.toNat 8 = 8 from rfl, hop seg hseg', hv, zeroExtend_bits_of_int_3 hn,
    add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hL hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    member_check_1_2_4_8]
  simp only [run_bind, canonical_address_p_run, decide_eq_true htc, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, run_pure, read_sptr_run hsp, Int.reduceNeg,
    show bits_of_int (-8) 64 = BitVec.ofInt 64 (-8) from rfl, add_ofInt_neg8,
    add_to_sptr_run sp (BitVec.ofInt 64 (-8)) (by rw [add_ofInt_neg8]; exact hsp8),
    alignment_checking_enabled_p_run h, Int.reduceBEq, show Int.toNat 8 = 8 from rfl,
    wime_size8_run h hrip hs 2 (by decide)]
  have hw : BitVec.setWidth 64
      (Sail.BitVec.signExtend (BitVec.setWidth 48 (pc + BitVec.ofNat 64 (L + n))) 128) =
      pc + BitVec.ofNat 64 (L + n) := by
    conv =>
      rhs
      rw [← show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
        pc + BitVec.ofNat 64 (L + n) from hcn]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Sail.BitVec.signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 128 by omega]
  rw [hw, show Sail.BitVec.truncate tgt 48 = tgt.setWidth 48 from rfl]
  rw [write_iptr_run
    (σ := { σ with mem := wr64 σ.mem (sp - 8#64) (pc + BitVec.ofNat 64 (L + n)) }) htgt hlog]
  dsimp only
  rw [write_sptr_run (by rw [get?_insert_ne (by decide)]; exact hlog)]

end KrakenRefinement.Model.AddrAny
