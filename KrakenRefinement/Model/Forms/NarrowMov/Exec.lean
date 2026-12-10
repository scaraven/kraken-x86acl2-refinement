import KrakenRefinement.Model.Forms.MemSrc.Exec
import KrakenRefinement.Model.Forms.AluReg.Mov
import KrakenRefinement.Model.Forms.Narrow.Exec

/-!
# Stage T3 (`NarrowMov`), model side: `mov` at operand size 1 or 2

The handlers after decode, for any prefix vector `pf` without lock, segment or address-size
override, with the operand size, the register reads and the destination write as hypotheses (as
E8's `nalu_eg_exec_run`), so one lemma serves the low-byte, high-byte and 16-bit registers:
* `nmov_mr_exec_run`: `88 /r`, `89 /r` with a register destination (mod = 11): `rm := reg`;
* `nmov_rm_exec_run`: `8A /r`, `8B /r`, any `r/m` operand (`MemSrc.OperandRead`): `reg := r/m`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemSrc
open KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Model.NarrowMov

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_8A (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x8A#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_rm pm sr tr pf rex 0x8A#8 modrm sib) := by
  rfl

/-- `88 /r` / `89 /r` with a register destination (mod = 11) after decode: the `rm` register is
written with the `reg` register's value `x`, at operand size `sz`. -/
theorem nmov_mr_exec_run {σ : XState} {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) {rex modrm : BitVec 8} (op : BitVec 8)
    (hop : op = 0x88#8 ∨ op = 0x89#8) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0x88#8) rex false pf false false
      false).run σ' = .ok (sz : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2) {x : BitVec 64}
    (hsrc : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok x σ)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      x rex).run σ = .ok () { σ with regs := R })
    (hlog : R.get? .log_register_writes = some false) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ =
      .ok () { σ with regs := R.insert .rip (pc + BitVec.ofNat 64 L) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 128) 64 = x := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have hd : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_mr .Mode_64bit sr tr pf rex op modrm 0#8) := by
    rcases hop with rfl | rfl
    · exact fun _ _ => dispatch_88 ..
    · exact fun _ _ => dispatch_89 ..
  have h8C : (op == 0x8C#8) = false := by rcases hop with rfl | rfl <;> rfl
  rw [hd]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, hsz, h8C, Bool.and_false, hsrc, hmod, select_segment_register_pf hseg hadr,
    run_pure]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) (by simpa using hcL), Nat.add_zero,
    check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true, ↓reduceIte, run_bind,
    x86_operand_to_reg_mem, BitVec.reduceBEq, Int.toNat_natCast, ev, hwr]
  exact write_iptr_run hcL hlog

/-- `8A /r` / `8B /r` after decode, any `r/m` operand: the operand read `hrd` at operand size
`sz` consumes `n` displacement bytes and yields `v`; the `reg` register is written with its low
64 bits (`hwr`, a GPR write). -/
theorem nmov_rm_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) {rex modrm sib : BitVec 8} (op : BitVec 8)
    (hop : op = 0x8A#8 ∨ op = 0x8B#8) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0x8A#8) rex false pf false false
      false).run σ' = .ok (sz : Int) σ')
    {v : BitVec 512} {a : BitVec 64} (hrd : OperandRead σ pc L sz rex modrm sib v n a)
    {q : Reg64} {V : BitVec 64}
    (hwr : (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      (Sail.BitVec.truncate v 64) rex).run σ = .ok () { σ with regs := gprSet σ.regs q V }) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      .ok () { σ with regs := (gprSet σ.regs q V).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hd : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_rm .Mode_64bit sr tr pf rex op modrm sib) := by
    rcases hop with rfl | rfl
    · exact fun _ _ => dispatch_8A ..
    · exact fun _ _ => dispatch_8B ..
  have h8E : (op == 0x8E#8) = false := by rcases hop with rfl | rfl <;> rfl
  rw [hd]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_rm, hsz, select_segment_register_pf hseg hadr, hadr, Int.toNat_natCast,
    hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, h8E, hwr]
  simpa only [run_bind] using fault_ms_iptr_run h _ _ hcn

end KrakenRefinement.Model.NarrowMov
