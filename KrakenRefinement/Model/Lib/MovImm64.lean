import KrakenRefinement.Model.Lib.MovImm
import KrakenRefinement.Model.Lib.AluImm

/-!
# Stage C1 library: 64-bit immediates (`mov r64, imm`)

The encoder emits `REX.W c7 /0 id` (imm32 sign-extended to 64 bits) when the value fits in 32
signed bits and the hint allows it, else `REX.W b8+r io` (`movabs`, 8 immediate bytes).

* `movoi64_step`: `REX.W b8+r io`, through the handler `x86_mov_op_en_oi` at operand size 8
  (`rme_size8_run` on the code bytes);
* `dispatch_C7_raw`, `movmi64_r_run`: `REX.W c7 /0 id` with mod = 11, through
  `x86_mov_op_en_mi` (`rme_size4_run`, sign extension of the imm32).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- `REX.W b8+r io` (`movabs r64, imm64`). -/
theorem movoi64_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 10, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (h1 : 0xB8 ≤ op.toNat) (h2 : op.toNat ≤ 0xBF) (f : Nat → BitVec 8)
    (himm : ∀ k < 8, σ.mem[memKey (pc + 2#64 + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (Sail.BitVec.truncate (0x07#8 &&& op) 3) rex
          0b00#2)) (rbAcc 8 f 8)).insert .rip (pc + 10#64) } := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp, hbyte⟩ := movoi_op_facts h1 h2
  rw [fde_rex_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 (by omega) hr2 hcode hnrex
    hvex hevex hmp]
  have hw := rexw_facts rex hr1 hr2
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcn : Canonical (pc + BitVec.ofNat 64 2) := hc 2 (by omega)
  have hci : ∀ k ≤ 7, Canonical (pc + 2#64 + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (2 + k) (by omega)
  have hlog := h.log_register_writes
  rw [dispatch_movoi _ _ _ _ _ _ _ _ h1 h2]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_oi, hbyte, select_operand_size_rexw hw]
  rw [show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 2).setWidth 48) 64 =
    pc + BitVec.ofNat 64 2 from hcn]
  simp only [run_bind, show Int.toNat 8 = 8 from rfl,
    rme_size8_run h hrip hci f himm 1 (by decide),
    show bits_of_int 8 48 = BitVec.ofNat 48 8 from rfl,
    add_to_iptr_off σ pc 2 8 hcn (by decide) (hc 10 (by omega)),
    check_instruction_length_ok (2 + 8) (by omega) hc0 (hc 10 (by omega)), is_some,
    Bool.false_eq_true, ↓reduceIte]
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 8 f 8) 256) 64 = rbAcc 8 f 8 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  rw [ev]
  simp only [write_rgfi_size8_run _ _ _ hlog]
  exact write_iptr_run (hc 10 (by omega))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

set_option maxRecDepth 4000 in
theorem dispatch_C7_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xC7#8 modrm sib =
      (if ((_get_modr_m_reg modrm) == 0b000#3) then (do
          if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
          x86_mov_op_en_mi pm sr tr pf rex 0xC7#8 modrm sib)
        else if (((_get_modr_m_reg modrm) == 0b111#3) && (((_get_modr_m_mod modrm) == 0b11#2) &&
            ((_get_modr_m_r_m modrm) == 0b000#3))) then (do
          if (((feature_flags_fn [":RTM"]) == 0) || (0xF0#8 == (_get_prefixes_lck pf))) then
            x86_fault "(:UD)" else pure ()
          x86_model_error "Opcode Unimplemented in x86isa!")
        else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)") :=
  rfl

/-- `REX.W c7 /0 id` with mod = 11: `mov r64, imm32` sign-extended. -/
theorem movmi64_r_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 7, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xC7#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (f : Nat → BitVec 8)
    (himm : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k)]? = some (f k))
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 0#3) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
          ((rbAcc 4 f 4).signExtend 64)).insert .rip (pc + BitVec.ofNat 64 7) } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  rw [fde_rex_modrm_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 hb2 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hns, dispatch_C7_raw]
  have hw := rexw_facts rex hr1 hr2
  have hci : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (3 + k) (by omega)
  have hlog := h.log_register_writes
  simp only [hreg, BitVec.reduceBEq, ↓reduceIte, run_bind, pfOf_lck, Bool.false_eq_true,
    run_pure, x86_mov_op_en_mi, hmod, hw, select_operand_size, in_64bit_mode, Bool.and_true,
    Bool.not_false, select_segment_register_pfOf]
  have e0 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e0, add_to_iptr_off σ pc 3 0 (hc 3 (by omega)) (by decide) (hc 3 (by omega))]
  simp only [Nat.add_zero, show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 3).setWidth 48) 64 =
    pc + BitVec.ofNat 64 3 from hc 3 (by omega), show Int.toNat 4 = 4 from rfl,
    rme_size4_run h hrip hci f himm 1 (by decide), show bits_of_int 4 48 = BitVec.ofNat 48 4 from rfl,
    add_to_iptr_off σ pc 3 4 (hc 3 (by omega)) (by decide) (hc 7 (by omega)),
    check_instruction_length_ok (3 + 4) (by omega) (canonical_of_offsets hc) (hc 7 (by omega)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, x86_operand_to_reg_mem, BitVec.reduceBEq,
    show Int.toNat 8 = 8 from rfl, show ((8 : Nat) : Int) = 8 from rfl, Int.reduceBEq]
  have ev : Sail.BitVec.truncate (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
      (Sail.BitVec.signExtend (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (rbAcc 4 f 4) 256) 32)
        64) 256) 128) 64 = (rbAcc 4 f 4).signExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,
      hi]
  rw [ev, write_rgfi_size8_run _ _ _ hlog]
  dsimp only
  exact write_iptr_run (hc 7 (by omega))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model
