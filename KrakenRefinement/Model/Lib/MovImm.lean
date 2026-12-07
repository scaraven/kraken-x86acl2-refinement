import KrakenRefinement.Model.Lib.Push

/-!
# Stage C1 library: 4-byte immediates, 32-bit register writes, and `mov r32, imm32` (`b8+r id`)

* `rme_size4_run`: a 4-byte zero-extended read (immediates are read through `rme_size` with
  `":X"`);
* `write_rgfi_size4_run`: a 32-bit GPR write zero-extends into the 64-bit register;
* `dispatch_movoi`: the opcode chain at `0xB8..0xBF`, for a symbolic opcode;
* `movoi32_exec_run`: the handler `x86_mov_op_en_oi` at operand size 4 (no REX.W);
* `movoi32_step_plain`, `movoi32_step_rex`: the model step of `b8+r id` and `41 b8+r id`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem rme_size4_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 4, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) :
    (rme_size .Mode_64bit 4 x seg rx false { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  simp only [rme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 4 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, rml_size, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    address_aligned_p4_run, BitVec.truncate_eq_setWidth, rml32_run h hrip hc f hmem rx]

/-- A 32-bit GPR write clears the upper half. -/
theorem write_rgfi_size4_run (i : BitVec 4) (v : BitVec 64) (rex : BitVec 8) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rgfi_size (bits_of_int 4 4) i v rex).run σ =
      .ok () { σ with regs := gprSet σ.regs (regOfIdx i) ((v.setWidth 32).setWidth 64) } := by
  simp +decide only [write_rgfi_size, wr32, ↓reduceIte]
  exact write_rgfi_run i _ hlog

set_option maxRecDepth 4000 in
/-- The `mov r, imm` opcodes 0xB8..0xBF, for a symbolic opcode. -/
theorem dispatch_movoi (pm sr tr pf rex op modrm sib) (h1 : 0xB8 ≤ op.toNat)
    (h2 : op.toNat ≤ 0xBF) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_oi pm sr tr pf rex op modrm sib) := by
  have : op = 0xB8#8 ∨ op = 0xB9#8 ∨ op = 0xBA#8 ∨ op = 0xBB#8 ∨ op = 0xBC#8 ∨ op = 0xBD#8 ∨
      op = 0xBE#8 ∨ op = 0xBF#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [SailChoice] in
/-- Decode facts of the opcodes 0xB8..0xBF. -/
theorem movoi_op_facts {op : BitVec 8} (h1 : 0xB8 ≤ op.toNat) (h2 : op.toNat ≤ 0xBF) :
    get_one_byte_prefix_array_code op = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
    (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit op = false ∧
    ((176 ≤b BitVec.toNatInt op) && (BitVec.toNatInt op ≤b 183)) = false := by
  have : op = 0xB8#8 ∨ op = 0xB9#8 ∨ op = 0xBA#8 ∨ op = 0xBB#8 ∨ op = 0xBC#8 ∨ op = 0xBD#8 ∨
      op = 0xBE#8 ∨ op = 0xBF#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The handler of `mov r32, imm32`, after decode (`n` bytes before the immediate). -/
theorem movoi32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (n : Nat) (hn : n + 4 ≤ 15)
    (hc : ∀ k ≤ n + 4, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hopr : _get_prefixes_opr pf = 0) {rex op : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (h1 : 0xB8 ≤ op.toNat) (h2 : op.toNat ≤ 0xBF)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 n + BitVec.ofNat 64 k)]? = some (f k)) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 n).setWidth 48)
        pf rex op 0#8 0#8).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (Sail.BitVec.truncate (0x07#8 &&& op) 3) rex
          0b00#2)) ((rbAcc 4 f 4).setWidth 64)).insert .rip (pc + BitVec.ofNat 64 (n + 4)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcn : Canonical (pc + BitVec.ofNat 64 n) := hc n (by omega)
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (n + k) (by omega)
  have hlog := h.log_register_writes
  obtain ⟨-, -, -, -, -, hbyte⟩ := movoi_op_facts h1 h2
  rw [dispatch_movoi _ _ _ _ _ _ _ _ h1 h2]
  simp only [run_bind, hlck, hopr, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    x86_mov_op_en_oi, hbyte, select_operand_size, in_64bit_mode, hw, Bool.not_false, Bool.and_true]
  rw [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 n).setWidth 48) 64 =
    pc + BitVec.ofNat 64 n from hcn]
  simp only [run_bind, show Int.toNat 4 = 4 from rfl,
    rme_size4_run h hrip hci f himm 1 (by decide),
    show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc n 4 hcn (by decide) (hc (n + 4) (by omega)),
    check_instruction_length_ok (n + 4) hn hc0 (hc (n + 4) (by omega)), is_some,
    Bool.false_eq_true, ↓reduceIte, write_rgfi_size4_run _ _ _ hlog]
  rw [write_iptr_run (hc (n + 4) (by omega))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  congr 3
  simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]

/-- `mov r32, imm32` without REX (`b8+r id`). -/
theorem movoi32_step_plain {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 5, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op) (h1 : 0xB8 ≤ op.toNat)
    (h2 : op.toNat ≤ 0xBF) (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + 1#64 + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (Sail.BitVec.truncate (0x07#8 &&& op) 3) 0#8
          0b00#2)) ((rbAcc 4 f 4).setWidth 64)).insert .rip (pc + 5#64) } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp, -⟩ := movoi_op_facts h1 h2
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hcode hnrex hvex hevex hmp]
  exact movoi32_exec_run h hrip 1 (by decide) hc (pfOf_lck _ _) (pfOf_opr _ _) (by decide) h1 h2
    f himm

/-- `mov r32, imm32` with a REX prefix without REX.W (`41 b8+r id` for r8d..r15d). -/
theorem movoi32_step_rex {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 6, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hw : logbitp_bits 3 rex = false)
    (h1 : 0xB8 ≤ op.toNat) (h2 : op.toNat ≤ 0xBF) (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + 2#64 + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (Sail.BitVec.truncate (0x07#8 &&& op) 3) rex
          0b00#2)) ((rbAcc 4 f 4).setWidth 64)).insert .rip (pc + 6#64) } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp, -⟩ := movoi_op_facts h1 h2
  rw [fde_rex_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 hr1 hr2 hcode hnrex hvex
    hevex hmp]
  exact movoi32_exec_run h hrip 2 (by decide) hc (pfOf_lck _ _) (pfOf_opr _ _) hw h1 h2 f himm

end KrakenRefinement.Model
