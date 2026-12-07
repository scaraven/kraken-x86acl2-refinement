import KrakenRefinement.Model.Lib.Push

/-!
# Stage C1 library: `pop r64` (`58+r`, `REX.B 58+r`)

* `dispatch_pop`: the opcode chain at `0x58..0x5F`, for a symbolic opcode;
* `pop_exec_run`: the handler `x86_pop_general_register` with the popped register symbolic;
* `pop_step_plain`, `pop_step_rex`: the whole model step of `58+r` and `41 58+r`.

The model reads 8 bytes at `rsp` (no canonicity check on the value), checks `rsp + 8`
canonical, writes `rsp := rsp + 8`, then the destination register, then `rip`. So for a
destination other than `rsp` the final register file is `gprSet (gprSet m rsp (sp + 8)) r v`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

set_option maxRecDepth 4000 in
/-- The `pop` opcodes 0x58..0x5F, for a symbolic opcode. -/
theorem dispatch_pop (pm sr tr pf rex op modrm sib) (h1 : 0x58 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x5F) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_pop_general_register pm sr tr pf rex op modrm sib) := by
  have : op = 0x58#8 ∨ op = 0x59#8 ∨ op = 0x5A#8 ∨ op = 0x5B#8 ∨ op = 0x5C#8 ∨ op = 0x5D#8 ∨
      op = 0x5E#8 ∨ op = 0x5F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The model's register of `pop` with opcode `op` and REX byte `rex`. -/
def popReg (op rex : BitVec 8) : Reg64 :=
  regOfIdx (reg_index (Sail.BitVec.truncate (op &&& 0x07#8) 3) rex 0b00#2)

/-- The handler of `pop r64`, after decode. -/
theorem pop_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (n : Nat) (hn : n ≤ 15) (hc0 : Canonical pc)
    (hcn : Canonical (pc + BitVec.ofNat 64 n)) {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex op : BitVec 8} (h1 : 0x58 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x5F) {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 8, Canonical (sp + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 n).setWidth 48)
        pf rex op 0#8 0#8).run σ = .ok ()
      { σ with
        regs := (gprSet (gprSet σ.regs .rsp (sp + 8#64)) (popReg op rex) (rbAcc 8 f 8)).insert
          .rip (pc + BitVec.ofNat 64 n) } := by
  have hs8 : Canonical (sp + 8#64) := hs 8 (by omega)
  have hc7 : ∀ k ≤ 7, Canonical (sp + BitVec.ofNat 64 k) := fun k hk => hs k (by omega)
  have hlog := h.log_register_writes
  have e8 : bits_of_int 8 64 = 8#64 := by decide
  rw [dispatch_pop _ _ _ _ _ _ _ _ h1 h2]
  simp only [run_bind, hlck, hopr, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_pop_general_register, select_operand_size, in_64bit_mode, Bool.not_true, Bool.and_false,
    Bool.false_and]
  simp only [run_bind, read_sptr_run hsp, e8, add_to_sptr_run sp 8#64 hs8,
    alignment_checking_enabled_p_run h, show Int.toNat 8 = 8 from rfl,
    rme_size8_run h hrip hc7 f hmem 2 (by decide),
    check_instruction_length_ok n hn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte]
  have hz : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 8 f 8) 256) 64 = rbAcc 8 f 8 := by
    simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  have hlog' : (gprSet σ.regs .rsp (sp + 8#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [hz, write_sptr_run hlog]
  dsimp only
  rw [write_rgfi_size8_run _ _ _ hlog']
  dsimp only
  have hlog'' : (gprSet (gprSet σ.regs .rsp (sp + 8#64)) (popReg op rex) (rbAcc 8 f 8)).get?
      .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog'
  exact write_iptr_run hcn hlog''

omit [SailChoice] in
/-- Decode facts of the opcodes 0x58..0x5F: no prefix, no REX, no VEX/EVEX, no ModRM. -/
theorem pop_op_facts {op : BitVec 8} (h1 : 0x58 ≤ op.toNat) (h2 : op.toNat ≤ 0x5F) :
    get_one_byte_prefix_array_code op = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
    (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit op = false := by
  have : op = 0x58#8 ∨ op = 0x59#8 ∨ op = 0x5A#8 ∨ op = 0x5B#8 ∨ op = 0x5C#8 ∨ op = 0x5D#8 ∨
      op = 0x5E#8 ∨ op = 0x5F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `pop r64` without REX (`58+r`). -/
theorem pop_step_plain {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op) (h1 : 0x58 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x5F) {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 8, Canonical (sp + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet (gprSet σ.regs .rsp (sp + 8#64)) (popReg op 0#8) (rbAcc 8 f 8)).insert
          .rip (pc + BitVec.ofNat 64 1) } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := pop_op_facts h1 h2
  rw [fde_plain_run h hrip hc hb0 hcode hnrex hvex hevex hmp]
  exact pop_exec_run h hrip 1 (by decide) (canonical_of_offsets hc) (hc 1 (by omega))
    (pfOf_lck _ _) (pfOf_opr _ _) h1 h2 hsp hs f hmem

/-- `pop r64` with a REX prefix (`REX.B 58+r` for r8..r15). -/
theorem pop_step_rex {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (h1 : 0x58 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x5F) {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 8, Canonical (sp + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (sp + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet (gprSet σ.regs .rsp (sp + 8#64)) (popReg op rex) (rbAcc 8 f 8)).insert
          .rip (pc + BitVec.ofNat 64 2) } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := pop_op_facts h1 h2
  rw [fde_rex_plain_run h hrip hc hb0 hb1 hr1 hr2 hcode hnrex hvex hevex hmp]
  exact pop_exec_run h hrip 2 (by decide) (canonical_of_offsets hc) (hc 2 (by omega))
    (pfOf_lck _ _) (pfOf_opr _ _) h1 h2 hsp hs f hmem

end KrakenRefinement.Model
