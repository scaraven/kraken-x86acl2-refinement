import KrakenRefinement.Model.Forms.NarrowMov.Exec
import KrakenRefinement.Model.Lib.MovImm

/-!
# Stage T3 (`NarrowMov`), model side: `mov r, imm` at operand size 1 or 2 (`B0+r ib`, `66 B8+r iw`)

`x86_mov_op_en_oi` after decode, for any prefix vector `pf` without lock, with the operand size
`sz`, the immediate read and the destination write as hypotheses, so one lemma serves the
low-byte, high-byte and 16-bit registers (the write goes through `NCorr` at the caller):
* `dispatch_movoi8`: the opcode chain at `0xB0..0xB7`, for a symbolic opcode;
* `movoi_facts`: decode facts of `0xB0..0xBF` (no ModRM, not a prefix);
* `nmovoi_exec_run`: the handler reads `sz` immediate bytes after the opcode and writes them.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.NarrowMov

variable [SailChoice]

set_option maxRecDepth 4000 in
/-- The `mov r8, imm8` opcodes 0xB0..0xB7, for a symbolic opcode. -/
theorem dispatch_movoi8 (pm sr tr pf rex op modrm sib) (h1 : 0xB0 ≤ op.toNat)
    (h2 : op.toNat ≤ 0xB7) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_oi pm sr tr pf rex op modrm sib) := by
  have : op = 0xB0#8 ∨ op = 0xB1#8 ∨ op = 0xB2#8 ∨ op = 0xB3#8 ∨ op = 0xB4#8 ∨ op = 0xB5#8 ∨
      op = 0xB6#8 ∨ op = 0xB7#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The `mov r, imm` opcodes 0xB0..0xBF reach `x86_mov_op_en_oi`. -/
theorem dispatch_movoiN (pm sr tr pf rex op modrm sib) (h1 : 0xB0 ≤ op.toNat)
    (h2 : op.toNat ≤ 0xBF) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_oi pm sr tr pf rex op modrm sib) := by
  by_cases h : op.toNat ≤ 0xB7
  · exact dispatch_movoi8 pm sr tr pf rex op modrm sib h1 h
  · exact dispatch_movoi pm sr tr pf rex op modrm sib (by omega) h2

omit [SailChoice] in
/-- Decode facts of the opcodes 0xB0..0xBF. -/
theorem movoi_facts {op : BitVec 8} (h1 : 0xB0 ≤ op.toNat) (h2 : op.toNat ≤ 0xBF) :
    get_one_byte_prefix_array_code op = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
    (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit op = false := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 16 ∧ op = BitVec.ofNat 8 (0xB0 + n) :=
    ⟨op.toNat - 0xB0, by omega, by apply BitVec.eq_of_toNat_eq; simp; omega⟩
  revert n; decide

/-- `mov r, imm` (`B0+r`, `B8+r`) after decode (`L` bytes before the immediate): the handler
reads the `sz`-byte immediate `hrd` and writes its low 64 bits to the register named by the
opcode and REX.B (`hwr`). -/
theorem nmovoi_exec_run {σ : XState} {pc : BitVec 64} (L sz : Nat) (hsz8 : sz ≤ 8)
    (hL : L + sz ≤ 15) (hc : ∀ k ≤ L + sz, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) {rex op : BitVec 8} (h1 : 0xB0 ≤ op.toNat)
    (h2 : op.toNat ≤ 0xBF)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit
      ((176 ≤b BitVec.toNatInt op) && (BitVec.toNatInt op ≤b 183)) rex false pf false false
      false).run σ' = .ok (sz : Int) σ')
    {V : BitVec 256}
    (hrd : (rme_size .Mode_64bit sz (pc + BitVec.ofNat 64 L) 1 ":X" false
      { mem_ptr? := false }).run σ = .ok V σ)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size (bits_of_int (sz : Int) 4)
      (reg_index (Sail.BitVec.truncate (0x07#8 &&& op) 3) rex 0b00#2)
      (Sail.BitVec.truncate V 64) rex).run σ = .ok () { σ with regs := R })
    (hlog : R.get? .log_register_writes = some false) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op 0#8 0#8).run σ =
      .ok () { σ with regs := R.insert .rip (pc + BitVec.ofNat 64 (L + sz)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcS : Canonical (pc + BitVec.ofNat 64 (L + sz)) := hc (L + sz) (Nat.le_refl _)
  rw [dispatch_movoiN _ _ _ _ _ _ _ _ h1 h2]
  simp only [run_bind, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_oi, hsz]
  rw [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
    pc + BitVec.ofNat 64 L from hcL]
  simp only [run_bind, Int.toNat_natCast, hrd,
    show bits_of_int (sz : Int) 48 = BitVec.ofNat 48 sz from bits_of_int_natCast _ _,
    add_to_iptr_off σ pc L sz hcL (by omega) hcS,
    check_instruction_length_ok (L + sz) hL hc0 hcS, is_some, Bool.false_eq_true, ↓reduceIte,
    hwr]
  exact write_iptr_run hcS hlog

end KrakenRefinement.Model.NarrowMov
