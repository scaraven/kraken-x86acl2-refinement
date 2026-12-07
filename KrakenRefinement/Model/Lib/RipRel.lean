import KrakenRefinement.Model.EffAddr
import KrakenRefinement.Model.Lib.AluImm

/-!
# Stage C1 library: rip-relative effective addresses, and `lea r64, [rip + disp32]`

* `effaddr_rip_run`: ModRM mod = 00, r/m = 101 in 64-bit mode, with no immediate after the
  displacement: the address is the next instruction's address plus the sign-extended disp32;
* `dispatch_8D_raw`, `lea_rip_run`: `REX.W 8d /r` with a rip-relative operand.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- `[rip + disp32]` (ModRM mod = 00, r/m = 101), the displacement at `pc + 3`, nothing after
it: the address is `pc + 7 + disp`. -/
theorem effaddr_rip_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {pc : BitVec 64}
    (hc : ∀ k ≤ 7, Canonical (pc + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8)
    (hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k)]? = some (f k))
    (rex sib : BitVec 8) :
    (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 3).setWidth 48) rex 5#3 0#2 sib
        0#3).run σ =
      .ok (pc + BitVec.ofNat 64 7 + (rbAcc 4 f 4).signExtend 64, 4) σ := by
  have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (3 + k) (by omega)
  have hx' : Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 3).setWidth 48) 64 =
      pc + BitVec.ofNat 64 3 := hc 3 (by omega)
  have hr4 := rime_size4_run h hrip hx f hd 1 (by decide) ":X"
  have h4 : bits_of_int (4 + BitVec.toNatInt (0#3)) 48 = BitVec.ofNat 48 4 := by decide
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, hx']
  simp +decide only [↓reduceIte, run_pure, run_bind, hr4, h4,
    add_to_iptr_off σ pc 3 4 (hc 3 (by omega)) (by decide) (hc 7 (by omega))]
  rw [toInt_setWidth48_of_canonical (hc 7 (by omega))]
  simp only [Sail.BitVec.signExtend, bits_of_int_toInt_add]

set_option maxRecDepth 4000 in
theorem dispatch_8D_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x8D#8 modrm sib =
      (do if (((_get_modr_m_mod modrm) == 0b11#2) || (0xF0#8 == (_get_prefixes_lck pf))) then
            x86_fault "(:UD)" else pure ()
          x86_lea pm sr tr pf rex 0x8D#8 modrm sib) := rfl

/-- `REX.W 8d /r` with ModRM mod = 00, r/m = 101: `lea r64, [rip + disp32]`. -/
theorem lea_rip_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 7, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x8D#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (f : Nat → BitVec 8)
    (hd : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k)]? = some (f k))
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 0#2)
    (hrm : _get_modr_m_r_m modrm = 5#3) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (pc + BitVec.ofNat 64 7 + (rbAcc 4 f 4).signExtend 64)).insert .rip
          (pc + BitVec.ofNat 64 7) } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hrm]
  rw [fde_rex_modrm_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 hb2 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hns, dispatch_8D_raw]
  have hw := rexw_facts rex hr1 hr2
  simp only [run_bind, hmod, pfOf_lck, BitVec.reduceBEq, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, x86_lea, select_operand_size_rexw hw,
    check_range_run 2 8 8 (by decide) (by decide), pfOf_adr, hrm,
    effaddr_rip_run h hrip hc f hd]
  have e4 : Sail.BitVec.zeroExtend (bits_of_int 4 3) 48 = BitVec.ofNat 48 4 := by decide
  have em : ∀ x : BitVec 64, sail_mask 64 (trunc_signed (Int.toNat 8) x) = x := fun x => by
    simp [sail_mask, trunc_signed, sail_mask_signed, Sail.BitVec.truncate]
  have hlog := h.log_register_writes
  rw [e4, add_to_iptr_off σ pc 3 4 (hc 3 (by omega)) (by decide) (hc 7 (by omega))]
  simp only [check_instruction_length_ok 7 (by omega) (canonical_of_offsets hc) (hc 7 (by omega)),
    is_some, Bool.false_eq_true, ↓reduceIte, run_bind, em, write_rgfi_size8_run _ _ _ hlog]
  exact write_iptr_run (hc 7 (by omega))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model
