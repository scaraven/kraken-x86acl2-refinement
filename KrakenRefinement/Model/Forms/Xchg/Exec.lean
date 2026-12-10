import KrakenRefinement.Model.Forms.Rmw.Exec

/-!
# Stage T1 (`xchg`), model side: dispatch and the handler `x86_xchg`

`x86_xchg` (`Out/Exchange.lean`) serves `86`/`87 /r` and `90+r`. For opcode `90` without REX.B it
only advances `rip` (`nop`, which is `xchg %ax, %ax` and `xchg %rax, %rax`); otherwise it reads
the `r/m` operand (`val1`; for `90+r` the accumulator), then the `reg` register (`val2`; for
`90+r` the register `r` with REX.B), writes `val2` to `r/m` (memory: at the address it read) and
then `val1` to `reg`. Its only fault path besides the operand access and the instruction-length
check is the dispatcher's `#UD` for a `lock` prefix (with a register `r/m` only), which the
encoder never emits; nothing depends on LOCK otherwise.
* `dispatch_xchg`, `dispatch_xchg_acc`: `one_byte_opcode_execute` is `x86_xchg` for `86 87` and
  for `90 .. 97` without a `lock` prefix;
* `xchg_rr_run` (`86`/`87`, mod = 11), `xchg_acc_run` (`90+r` with `r` ≠ 0 or REX.B),
  `xchg_nop_run` (`90` without REX.B) and `xchg_mem_run` (`86`/`87` with a memory operand at `ea`,
  operand size `sz`, the store at the address of the load) reduce the handler to its writes.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Xchg

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_xchg (sr tr pf rex op modrm sib) (h : op = 0x86#8 ∨ op = 0x87#8)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_xchg .Mode_64bit sr tr pf rex op modrm sib := by
  rcases h with rfl | rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck]

/-- The opcodes `90 .. 97`. -/
def IsAccOp (op : BitVec 8) : Prop :=
  op = 0x90#8 ∨ op = 0x91#8 ∨ op = 0x92#8 ∨ op = 0x93#8 ∨ op = 0x94#8 ∨ op = 0x95#8 ∨
  op = 0x96#8 ∨ op = 0x97#8

set_option maxRecDepth 4000 in
theorem dispatch_xchg_acc (sr tr pf rex op modrm sib) (h : IsAccOp op)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_xchg .Mode_64bit sr tr pf rex op modrm sib := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck]

/-- `86`/`87 /r` with both operands registers (mod = 11), operand size `sz`: the model reads the
`r/m` register (`a`) and the `reg` register (`b`), writes `b` to `r/m` and then `a` to `reg`. -/
theorem xchg_rr_run {σ : XState} {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hop : op = 0x86#8 ∨ op = 0x87#8)
    (hlck : _get_prefixes_lck pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0x86#8) rex false pf false false
      false).run σ' = .ok (sz : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2) {a b : BitVec 64}
    (hrm : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      rex).run σ = .ok a σ)
    (hreg : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok b σ)
    {σ1 σ2 : XState}
    (hw1 : (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
      b rex).run σ = .ok () σ1)
    (hw2 : (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      a rex).run σ1 = .ok () σ2) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ =
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ2 := by
  rw [dispatch_xchg _ _ _ _ _ _ _ hop hlck]
  have h9 : ¬ ((ash_int (BitVec.toNatInt op) (-4)) = 9) := by rcases hop with rfl | rfl <;> decide
  have h9' : ¬ (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 = 0x9#4) := by
    rcases hop with rfl | rfl <;> decide
  have h90 : (op == 0x90#8) = false := by rcases hop with rfl | rfl <;> decide
  simp only [x86_xchg, h90, Bool.false_and, Bool.false_eq_true, ↓reduceIte, run_bind, hsz,
    select_segment_register_pf hseg hadr, hmod, beq_iff_eq, h9, h9', Int.toNat_natCast,
    Model.Narrow.operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hrm]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e5 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend b 128) 64 = b := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hreg,
    x86_operand_to_reg_mem, BitVec.reduceBEq, e3, e5, hw1, hw2]

/-- `90+r` other than `nop` (`r` ≠ 0 or REX.B), operand size `sz`: the model reads the
accumulator (`a`) and register `r` (`b`, register number with REX.B), writes `b` to the
accumulator and then `a` to `r`. -/
theorem xchg_acc_run {σ : XState} {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hop : IsAccOp op)
    (hnop : (op == 0x90#8 && !logbitp_bits 0 rex) = false)
    (hlck : _get_prefixes_lck pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0x86#8) rex false pf false false
      false).run σ' = .ok (sz : Int) σ')
    {a b : BitVec 64}
    (hacc : (rgfi_size (bits_of_int (sz : Int) 4) 0#4 rex).run σ = .ok a σ)
    (hreg : (rgfi_size (bits_of_int (sz : Int) 4)
      (reg_index (Sail.BitVec.truncate (0x07#8 &&& op) 3) rex 0#2) rex).run σ = .ok b σ)
    {σ1 σ2 : XState}
    (hw1 : (write_rgfi_size (bits_of_int (sz : Int) 4) 0#4 b rex).run σ = .ok () σ1)
    (hw2 : (write_rgfi_size (bits_of_int (sz : Int) 4)
      (reg_index (Sail.BitVec.truncate (0x07#8 &&& op) 3) rex 0#2) a rex).run σ1 = .ok () σ2) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ2 := by
  rw [dispatch_xchg_acc _ _ _ _ _ _ _ hop hlck]
  have h9 : ((ash_int (BitVec.toNatInt op) (-4)) = 9) := by
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h9' : (bits_of_int 9 4 = 0x9#4) := by decide
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [x86_xchg, hnop, Bool.false_eq_true, ↓reduceIte, run_bind, hsz,
    select_segment_register_pf hseg hadr, beq_iff_eq, h9, hacc, run_pure]
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hreg, e3, hw1, hw2, h9']

/-- `90` without REX.B (`nop`, `xchg %ax, %ax` under `66`, `xchg %rax, %rax` under REX.W): the
model only advances `rip`. -/
theorem xchg_nop_run {σ : XState} {pc : BitVec 64} (L : Nat)
    {pf : BitVec 52} {rex modrm sib : BitVec 8} (hrex : logbitp_bits 0 rex = false)
    (hlck : _get_prefixes_lck pf = 0) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0x90#8 modrm sib).run σ =
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [dispatch_xchg_acc _ _ _ _ _ _ _ (.inl rfl) hlck]
  simp [x86_xchg, hrex]

/-- `86`/`87 /r` with a memory `r/m` at `ea` (from `hea`, displacement length `d`), operand size
`sz`: the model reads `sz` bytes at `ea`, reads the `reg` register (`b`), stores the low `sz` bytes
of `b` at the same `ea`, and then writes the loaded value to `reg` (`hw`, on the state after the
store). -/
theorem xchg_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hop : op = 0x86#8 ∨ op = 0x87#8)
    (hlck : _get_prefixes_lck pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0x86#8) rex false pf false false
      false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {b : BitVec 64}
    (hreg : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok b σ)
    {σ2 : XState}
    (hw : (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      ((rbAcc sz g sz).setWidth 64) rex).run
        { σ with mem := wrN sz σ.mem ea (b.setWidth (8 * sz)) } = .ok () σ2) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run σ2 := by
  rw [dispatch_xchg _ _ _ _ _ _ _ hop hlck]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  have h9 : ¬ ((ash_int (BitVec.toNatInt op) (-4)) = 9) := by rcases hop with rfl | rfl <;> decide
  have h9' : ¬ (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 = 0x9#4) := by
    rcases hop with rfl | rfl <;> decide
  have h90 : (op == 0x90#8) = false := by rcases hop with rfl | rfl <;> decide
  simp only [x86_xchg, h90, Bool.false_and, Bool.false_eq_true, ↓reduceIte, run_bind, hsz,
    select_segment_register_pf hseg hadr, hadr, beq_iff_eq, h9, h9', Int.toNat_natCast]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, hreg, Rmw.trunc_ze_rbAcc sz hs8]
  simp only [x86_operand_to_reg_mem, hm3, Bool.false_eq_true, ↓reduceIte,
    alignment_checking_enabled_p_run h, Bool.and_false, run_bind, run_pure,
    zeroExtend128_256, Rep.wme_sizeN_run h hrip sz hsz4 hcea _ (seg_ok _),
    Rmw.ze128_setWidth sz hs8, hw]

end KrakenRefinement.Model.Xchg
