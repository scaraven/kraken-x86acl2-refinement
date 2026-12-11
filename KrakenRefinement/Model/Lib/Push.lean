import KrakenRefinement.Model.Mem64
import KrakenRefinement.Model.Decode
import KrakenRefinement.Model.Mode

/-!
# Stage C1 library: REX + opcode decode without ModRM, and `push r64` (`50+r`, `REX.B 50+r`)

* `fde_rex_plain_run`: a REX byte and a one-byte opcode without ModRM (the `REX.B 50+r`,
  `REX.B 58+r`, `REX.W b8+r` shapes);
* `dispatch_push`: the opcode chain at `0x50..0x57`, for a symbolic opcode;
* `push_exec_run`: the handler `x86_push_general_register` with the pushed register symbolic;
* `push_step_plain`, `push_step_rex`: the whole model step of `50+r` and `41 50+r`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- REX, then one opcode byte without ModRM. -/
theorem fde_rex_plain_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = false) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 2).setWidth 48)
        (pfOf op 1#4) rex op 0#8 0#8).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfOf op 1#4, rex) σ := by
    rw [get_prefixes,
        get_prefixes_rex_run h hrip hc0 (by simpa using hc 1 (by omega)) hb0 hr1 hr2 1024
            (by decide) 15 (by decide) (by decide),
      get_prefixes_opcode_run h hrip hb1 hcode hnrex _ (by decide) _ (by decide)]
    rfl
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, pfOf_num,
    pfOf_nxt]
  rw [show (1 + BitVec.toNatInt (1#4) : Int) = ((2 : Nat) : Int) by decide, bits_of_int_natCast,
    add_to_iptr_run σ 2 hc0 (by decide) (hc 2 (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and,
    run_pure, Mk_modr_m, Mk_sib]
  simp only [select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, run_pure]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + 2#64).setWidth 48)
    (pfOf op 1#4) rex op 0#8 0#8).run σ <;> rfl

set_option maxRecDepth 4000 in
/-- The `push` opcodes 0x50..0x57, for a symbolic opcode. -/
theorem dispatch_push (pm sr tr pf rex op modrm sib) (h1 : 0x50 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x57) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_push_general_register pm sr tr pf rex op modrm sib) := by
  have : op = 0x50#8 ∨ op = 0x51#8 ∨ op = 0x52#8 ∨ op = 0x53#8 ∨ op = 0x54#8 ∨ op = 0x55#8 ∨
      op = 0x56#8 ∨ op = 0x57#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [SailChoice] in
/-- Two register writes to distinct keys commute. -/
theorem insert_insert_ne (m : Std.ExtDHashMap Register RegisterType) {a b : Register}
    (hab : a ≠ b) (x : RegisterType a) (y : RegisterType b) :
    (m.insert a x).insert b y = (m.insert b y).insert a x := by
  apply Std.ExtDHashMap.ext_get?
  intro k
  by_cases hb : b = k
  · subst hb
    rw [get?_insert_self', get?_insert_ne hab, get?_insert_self']
  · by_cases ha : a = k
    · subst ha
      rw [get?_insert_ne hb, get?_insert_self', get?_insert_self']
    · rw [get?_insert_ne hb, get?_insert_ne ha, get?_insert_ne ha, get?_insert_ne hb]

omit [SailChoice] in
theorem gprSet_insert_rip (m : Std.ExtDHashMap Register RegisterType) (r : Reg64)
    (v x : BitVec 64) :
    (gprSet m r v).insert .rip x = gprSet (m.insert .rip x) r v := by
  cases r <;> exact insert_insert_ne m (by decide) _ _

/-- The handler of `push r64`, after decode: read the register (before `rsp` moves, so
`push rsp` pushes the old value), store it at `rsp - 8`, write `rsp` and `rip`. -/
theorem push_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (n : Nat) (hn : n ≤ 15) (hc0 : Canonical pc)
    (hcn : Canonical (pc + BitVec.ofNat 64 n)) {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex op : BitVec 8} (h1 : 0x50 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x57) {sp v : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k))
    (hv : gprGet? σ.regs (regOfIdx (reg_index (loghead_bits 3 op) rex 0b00#2)) = some v) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 n).setWidth 48)
        pf rex op 0#8 0#8).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + BitVec.ofNat 64 n)) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) v } := by
  have hsp8 : Canonical (sp - 8#64) := canonical_of_offsets hs
  have hlog := h.log_register_writes
  rw [dispatch_push _ _ _ _ _ _ _ _ h1 h2]
  simp only [run_bind, hlck, hopr, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_push_general_register, select_operand_size, in_64bit_mode, Bool.not_true, Bool.and_false,
    Bool.false_and]
  simp only [run_bind, read_sptr_run hsp,
    show bits_of_int (-8) 64 = BitVec.ofInt 64 (-8) from rfl, add_ofInt_neg8,
    add_to_sptr_run sp (BitVec.ofInt 64 (-8)) (by rw [add_ofInt_neg8]; exact hsp8),
    rgfi_size8_run, hv, show Int.toNat 8 = 8 from rfl,
    check_instruction_length_ok n hn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    alignment_checking_enabled_p_run h,
    show Sail.BitVec.signExtend (Sail.BitVec.truncate (sp - 8#64) 48) 64 = sp - 8#64 from hsp8,
    zeroExtend256 v (by decide), zeroExtend128_256, wme_size8_run h hrip hs 2 (by decide)]
  have hz : (Sail.BitVec.zeroExtend v 128).setWidth 64 = v := by
    simp [Sail.BitVec.zeroExtend]
  have hlog' : (gprSet σ.regs .rsp (sp - 8#64)).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  rw [hz, write_sptr_run (σ := { σ with mem := wr64 σ.mem (sp - 8#64) v }) hlog]
  dsimp only
  rw [write_iptr_run hcn hlog', gprSet_insert_rip]

omit [SailChoice] in
/-- Decode facts of the opcodes 0x50..0x57: no prefix, no REX, no VEX/EVEX, no ModRM. -/
theorem push_op_facts {op : BitVec 8} (h1 : 0x50 ≤ op.toNat) (h2 : op.toNat ≤ 0x57) :
    get_one_byte_prefix_array_code op = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
    (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit op = false := by
  have : op = 0x50#8 ∨ op = 0x51#8 ∨ op = 0x52#8 ∨ op = 0x53#8 ∨ op = 0x54#8 ∨ op = 0x55#8 ∨
      op = 0x56#8 ∨ op = 0x57#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `push r64` without REX (`50+r`). -/
theorem push_step_plain {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op) (h1 : 0x50 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x57) {sp v : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k))
    (hv : gprGet? σ.regs (regOfIdx (reg_index (loghead_bits 3 op) 0#8 0b00#2)) = some v) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + BitVec.ofNat 64 1)) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) v } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := push_op_facts h1 h2
  rw [fde_plain_run h hrip hc hb0 hcode hnrex hvex hevex hmp]
  exact push_exec_run h hrip 1 (by decide) (canonical_of_offsets hc) (hc 1 (by omega))
    (pfOf_lck _ _) (pfOf_opr _ _) h1 h2 hsp hs hv

/-- `push r64` with a REX prefix (`REX.B 50+r` for r8..r15). -/
theorem push_step_rex {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (h1 : 0x50 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x57) {sp v : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp)
    (hs : ∀ k ≤ 7, Canonical (sp - 8#64 + BitVec.ofNat 64 k))
    (hv : gprGet? σ.regs (regOfIdx (reg_index (loghead_bits 3 op) rex 0b00#2)) = some v) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := gprSet (σ.regs.insert .rip (pc + BitVec.ofNat 64 2)) .rsp (sp - 8#64)
        mem := wr64 σ.mem (sp - 8#64) v } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := push_op_facts h1 h2
  rw [fde_rex_plain_run h hrip hc hb0 hb1 hr1 hr2 hcode hnrex hvex hevex hmp]
  exact push_exec_run h hrip 2 (by decide) (canonical_of_offsets hc) (hc 2 (by omega))
    (pfOf_lck _ _) (pfOf_opr _ _) h1 h2 hsp hs hv

end KrakenRefinement.Model
