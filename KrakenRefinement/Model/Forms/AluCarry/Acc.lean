import KrakenRefinement.Model.Forms.AluImm.AluRI32

/-!
# Batch `AluCarry`, model side: the accumulator forms `op rax/eax, imm32` of every ALU operation

`Model/Forms/AluImm/Acc.lean` covers the accumulator opcodes `05 0D 25 2D 3D` (add or and sub
cmp). Here the same runs (`alu_rax_i64_runG`, `alu_eax_i32_runG`, copies of `alu_rax_i64_run` and
`alu_eax_i32_run`) for all eight full-width opcodes `05+8k` and for `A9` (`test`), so that `adc`
(`15`), `sbb` (`1D`), `xor` (`35`) and `test` (`A9`) get them too. `accNumG` is the model's
handler number of each (`dispatch_accG` checks it against `one_byte_opcode_execute`).

The lemmas sit in namespace `Model.AluImm` next to the originals they copy; they are shared by
the batches `AluCarry` and `Reg32`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The model's operation number of the full-width accumulator opcode `op` (`05+8k`, and `A9`
for `test`). -/
def accNumG (op : BitVec 8) : Nat :=
  if op = 0x05#8 then 0 else if op = 0x0D#8 then 1 else if op = 0x15#8 then 2 else
  if op = 0x1D#8 then 6 else if op = 0x25#8 then 3 else if op = 0x2D#8 then 4 else
  if op = 0x35#8 then 5 else if op = 0x3D#8 then 8 else 7

/-- The nine full-width accumulator opcodes: `05+8k` and `A9` (`test`). -/
def IsAccG (op : BitVec 8) : Prop :=
  op = 0x05#8 ∨ op = 0x0D#8 ∨ op = 0x15#8 ∨ op = 0x1D#8 ∨ op = 0x25#8 ∨ op = 0x2D#8 ∨
    op = 0x35#8 ∨ op = 0x3D#8 ∨ op = 0xA9#8

set_option maxRecDepth 4000 in
theorem dispatch_accG (pm sr tr pf rex op modrm sib) (h : IsAccG op) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i (accNumG op) pm sr tr pf rex op modrm
            sib) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [SailChoice] in
/-- Decode facts of the accumulator opcodes. -/
theorem accG_op_facts {op : BitVec 8} (h : IsAccG op) :
    get_one_byte_prefix_array_code op = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
    (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit op = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dispatch_accG' (sr tr rex op) (pn : BitVec 4) (h : IsAccG op) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf op pn) rex op 0#8 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i (accNumG op) .Mode_64bit sr tr (pfOf op pn)
        rex op 0#8 0#8 := by
  rw [dispatch_accG _ _ _ _ _ _ _ _ h]; simp [pfOf_lck]

theorem alu_rax_i64_runG {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 6, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hop : IsAccG op)
    (hbyte : (0x00#8 == (0x01#8 &&& op)) = false)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 2 + BitVec.ofNat 64 k)]? = some (f k))
    {a : BitVec 64} (hrax : gprGet? σ.regs .rax = some a)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ',
      (gpr_arith_logic_spec 8 (accNumG op) a ((rbAcc 4 f 4).signExtend 64) fl).run σ' =
      .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 6).setWidth 48)).run
        { σ with regs := aluWrite (accNumG op) σ.regs .rax r } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := accG_op_facts hop
  have hw := rexw_facts rex hr1 hr2
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc2 : Canonical (pc + BitVec.ofNat 64 2) := hc 2 (by omega)
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 2 + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (2 + k) (by omega)
  rw [fde_rex_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 (by omega) hr2 hcode hnrex
    hvex hevex hmp, dispatch_accG' _ _ _ _ _ hop]
  simp only [x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i, run_bind, hbyte]
  simp only [select_operand_size, in_64bit_mode, hw, Bool.not_false, Bool.and_true, ↓reduceIte,
    run_pure, Bool.false_eq_true, Bool.true_and]
  have hr0 : gprGet? σ.regs (regOfIdx 0x0#4) = some a := hrax
  simp only [rgfi_size8_run, hr0,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 2).setWidth 48) 64 =
      pc + BitVec.ofNat 64 2 from hc2, show Int.toNat 4 = 4 from rfl,
    rme_size4_run h hrip hci f himm 1 (by decide), run_bind,
    show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc 2 4 hc2 (by decide) (hc 6 (by omega)), Nat.reduceAdd,
    truncate_signExtend_49,
    check_instruction_length_ok 6 (by omega) hc0 (hc 6 (by omega)), is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf]
  have e3 : Sail.BitVec.signExtend (Sail.BitVec.truncate
      (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256) 32) 64 = (rbAcc 4 f 4).signExtend 64 := by
    simp [Sail.BitVec.signExtend, Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, show ((8 : Int) == 8) = true from rfl, ↓reduceIte,
    show Int.toNat 8 = 8 from rfl, hspec]
  have hlog := h.log_register_writes
  unfold aluWrite
  cases hw7 : (accNumG op == 8 || accNumG op == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, write_rgfi_size8_run _ _ _ hlog, run_bind]
    rfl
  · simp only [↓reduceIte]
    rw [run_bind]

theorem alu_eax_i32_runG {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 5, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op) (hop : IsAccG op)
    (hbyte : (0x00#8 == (0x01#8 &&& op)) = false)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 1 + BitVec.ofNat 64 k)]? = some (f k))
    {a : BitVec 64} (hrax : gprGet? σ.regs .rax = some a)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 4 (accNumG op) ((a.setWidth 32).setWidth 64)
      ((rbAcc 4 f 4).setWidth 64) fl).run σ' = .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 5).setWidth 48)).run
        { σ with regs := aluWrite32 (accNumG op) σ.regs .rax r } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := accG_op_facts hop
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc1 : Canonical (pc + BitVec.ofNat 64 1) := hc 1 (by omega)
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 1 + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (1 + k) (by omega)
  rw [fde_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hcode hnrex hvex hevex hmp,
    dispatch_accG' _ _ _ _ _ hop]
  simp only [x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i, run_bind, hbyte]
  simp only [select_operand_size, in_64bit_mode, pfOf_opr,
    show logbitp_bits 3 0#8 = false by decide,
    Bool.not_false, Bool.and_true, Bool.and_false, ↓reduceIte, run_pure, Bool.false_eq_true,
    Bool.true_and, BitVec.reduceBEq]
  have hr0 : gprGet? σ.regs (regOfIdx 0x0#4) = some a := hrax
  simp only [rgfi_size4_run, hr0,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 1).setWidth 48) 64 =
      pc + BitVec.ofNat 64 1 from hc1, show Int.toNat 4 = 4 from rfl,
    rme_size4_run h hrip hci f himm 1 (by decide), run_bind,
    show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc 1 4 hc1 (by decide) (hc 5 (by omega)), Nat.reduceAdd,
    truncate_signExtend_49,
    check_instruction_length_ok 5 (by omega) hc0 (hc 5 (by omega)), is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf]
  have e3 : Sail.BitVec.zeroExtend (Sail.BitVec.truncate
      (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256) 32) 64 = (rbAcc 4 f 4).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [e3, show ((4 : Int) == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte, hspec]
  have hlog := h.log_register_writes
  unfold aluWrite32
  cases hw7 : (accNumG op == 8 || accNumG op == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, write_rgfi_size4_run _ _ _ hlog, run_bind]
    rfl
  · simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model.AluImm
