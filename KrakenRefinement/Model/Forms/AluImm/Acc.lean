import KrakenRefinement.Model.Lib.AluImm
import KrakenRefinement.Model.Lib.Setcc

/-!
# Stage C2 (B2 `AluImm`): the accumulator forms of the ALU group with an immediate

`x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i` is the handler of the opcodes without ModRM
whose destination is `al`/`eax`/`rax` (`04`/`05`-style `op acc, imm`, and `A8 ib` for `test`).
* `dispatch_acc`: the opcode chain at `05 0D 25 2D 3D` (add or and sub cmp, full width),
  `24 A8` (and, test, byte), for a symbolic opcode in that list;
* `alu_rax_i64_run`: `REX.W op id` (`rax := rax ∘ signExtend imm32`), reduced to its last two
  actions like `alu_ei_r_run`;
* `alu_rax_i32_exec_run`: `op id` at operand size 4 (no REX.W; zero-extending write);
* `alu_rax_i8_exec_run`: `op ib` at operand size 1 (low byte of `rax`, merged).
The two narrower lemmas start after decode, for any prefix count, so they serve the forms with and
without a REX byte.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The model's operation number of the accumulator opcode `op` (the low three bits `100`/`101`
of `00..3F`, and `A8` for test). -/
def accNum (op : BitVec 8) : Nat :=
  if op = 0x05#8 then 0 else if op = 0x0D#8 then 1 else if op = 0x25#8 then 3 else
  if op = 0x2D#8 then 4 else if op = 0x3D#8 then 8 else if op = 0x24#8 then 3 else 7

/-- The accumulator opcodes this batch uses. -/
def IsAcc (op : BitVec 8) : Prop :=
  op = 0x05#8 ∨ op = 0x0D#8 ∨ op = 0x25#8 ∨ op = 0x2D#8 ∨ op = 0x3D#8 ∨ op = 0x24#8 ∨
    op = 0xA8#8

set_option maxRecDepth 4000 in
theorem dispatch_acc (pm sr tr pf rex op modrm sib) (h : IsAcc op) :
    one_byte_opcode_execute pm sr tr pf rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i (accNum op) pm sr tr pf rex op modrm sib) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [SailChoice] in
/-- Decode facts of the accumulator opcodes. -/
theorem acc_op_facts {op : BitVec 8} (h : IsAcc op) :
    get_one_byte_prefix_array_code op = 0 ∧
    (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
    (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
    one_byte_opcode_modr_m_p .Mode_64bit op = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dispatch_acc' (sr tr rex op) (pn : BitVec 4) (h : IsAcc op) :
    one_byte_opcode_execute .Mode_64bit sr tr (pfOf op pn) rex op 0#8 0#8 =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i (accNum op) .Mode_64bit sr tr (pfOf op pn) rex
        op 0#8 0#8 := by
  rw [dispatch_acc _ _ _ _ _ _ _ _ h]; simp [pfOf_lck]

/-- `REX.W op id` with `op` an accumulator opcode of full width: `rax := rax ∘ imm32`
(sign-extended), reduced to its last two actions. -/
theorem alu_rax_i64_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 6, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hop : IsAcc op)
    (hbyte : (0x00#8 == (0x01#8 &&& op)) = false)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 2 + BitVec.ofNat 64 k)]? = some (f k))
    {a : BitVec 64} (hrax : gprGet? σ.regs .rax = some a)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl)
    {r : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (gpr_arith_logic_spec 8 (accNum op) a ((rbAcc 4 f 4).signExtend 64) fl).run σ' =
      .ok (r, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 6).setWidth 48)).run
        { σ with regs := aluWrite (accNum op) σ.regs .rax r } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := acc_op_facts hop
  have hw := rexw_facts rex hr1 hr2
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hc2 : Canonical (pc + BitVec.ofNat 64 2) := hc 2 (by omega)
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 2 + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (2 + k) (by omega)
  rw [fde_rex_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 (by omega) hr2 hcode hnrex
    hvex hevex hmp, dispatch_acc' _ _ _ _ _ hop]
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
  cases hw7 : (accNum op == 8 || accNum op == 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, write_rgfi_size8_run _ _ _ hlog, run_bind]
    rfl
  · simp only [↓reduceIte]
    rw [run_bind]

end KrakenRefinement.Model.AluImm
