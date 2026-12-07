import KrakenRefinement.Model.EffAddr
import KrakenRefinement.Model.Dispatch

/-!
# Model step: `mov r64, [base + disp8/disp32]` (REX.W 8B /r, mod = 01/10, r/m ≠ 100)
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- Shared part of the two displacement forms: the effective address `ea` and the displacement
length `n` come from an `x86_effective_addr` run. -/
theorem mov_load_core {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {n : Nat} (hn : n ≤ 4)
    (hc : ∀ k ≤ 3 + n, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x8B#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hrm : _get_modr_m_r_m modrm ≠ 4#3) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 3).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) 0#8 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (rbAcc 8 f 8)).insert .rip (pc + BitVec.ofNat 64 (3 + n)) } := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hrm]
  rw [fde_rex_modrm_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 hb2 (by omega) hr2 (by decide)
    (by decide) (by decide) (by decide) (by decide) hns, dispatch_8B]
  have hw := rexw_facts rex hr1 hr2
  have e1 : (0#1 == Sail.BitVec.truncate (0x8B#8 &&& 1#8) 1) = false := by decide
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_rm]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [select_operand_size_rexw hw, select_segment_register_pfOf, pfOf_adr, BitVec.reduceBEq]
  generalize hs : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 || (!_get_modr_m_mod modrm == 3#2 && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base 0#8 == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base 0#8 == 5#3))) = true then 2 else 3) = seg
  have hseg : (seg == 4 || seg == 5) = false := by subst hs; split <;> rfl
  have hlog := h.log_register_writes
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    show ((8 : Int)).toNat = 8 from rfl, hea, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, rme_size8_run h hrip hcea f hmem seg hseg]
  have hc0 : Canonical pc := by simpa using hc 0 (by omega)
  have hc3 : Canonical (pc + BitVec.ofNat 64 3) := hc 3 (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (3 + n)) := hc (3 + n) (Nat.le_refl _)
  have en : Sail.BitVec.zeroExtend (bits_of_int (n : Int) 3) 48 = BitVec.ofNat 48 n := by
    rw [bits_of_int_natCast]; apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  have ev : Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (rbAcc 8 f 8) 256) 512) 64
      = rbAcc 8 f 8 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  generalize hR : gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (rbAcc 8 f 8) = R
  have hRo : ∀ k, (∀ q, gpr q ≠ k) → R.get? k = σ.regs.get? k := by
    intro k hk; rw [← hR]; exact get?_gprSet_of_not_gpr _ _ _ hk
  simp only [en, add_to_iptr_off σ pc 3 n hc3 (by omega) hcn,
    check_instruction_length_ok (3 + n) (by omega) hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, ev, write_rgfi_size8_run _ _ _ hlog, hR]
  have nt : ∀ q, gpr q ≠ .fault_reg ∧ gpr q ≠ .ms_reg ∧ gpr q ≠ .log_register_writes := by
    intro q; cases q <;> decide
  simp only [fault, ms, readReg_run (σ := { σ with regs := R })
      (show R.get? .fault_reg = some false by rw [hRo _ (fun q => (nt q).1)]; exact h.fault_reg),
    readReg_run (σ := { σ with regs := R })
      (show R.get? .ms_reg = some false by rw [hRo _ (fun q => (nt q).2.1)]; exact h.ms_reg),
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact write_iptr_run hcn (by rw [hRo _ (fun q => (nt q).2.2)]; exact hlog)

/-- `mov r64, [base + disp8]`: REX.W 8B, mod = 01, r/m ≠ 100, one displacement byte. -/
theorem mov_load_disp8_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm d : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x8B#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some d)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 1#2)
    (hrm : _get_modr_m_r_m modrm ≠ 4#3) {base : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some base)
    (hcea : ∀ k ≤ 7, Canonical (base + d.signExtend 64 + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (base + d.signExtend 64 + BitVec.ofNat 64 k)]? = some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (rbAcc 8 f 8)).insert .rip (pc + BitVec.ofNat 64 4) } :=
  mov_load_core h hrip (n := 1) (by omega) hc hb0 hb1 hb2 hr1 hr2 (by rw [hmod]; decide) hrm
    (by rw [hmod]; exact effaddr_disp8_run h hrip (hc 3 (by omega)) hb3 rex _ hrm 0#8 hbase) hcea f hmem

/-- `mov r64, [base + disp32]`: REX.W 8B, mod = 10, r/m ≠ 100, four displacement bytes. -/
theorem mov_load_disp32_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 7, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x8B#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm) (g : Nat → BitVec 8)
    (hdisp : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k)]? = some (g k))
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 2#2)
    (hrm : _get_modr_m_r_m modrm ≠ 4#3) {base : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some base)
    (hcea : ∀ k ≤ 7, Canonical (base + (rbAcc 4 g 4).signExtend 64 + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (base + (rbAcc 4 g 4).signExtend 64 + BitVec.ofNat 64 k)]? =
      some (f k)) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (rbAcc 8 f 8)).insert .rip (pc + BitVec.ofNat 64 7) } := by
  have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 k) := by
    intro k hk
    have := hc (3 + k) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact mov_load_core h hrip (n := 4) (by omega) hc hb0 hb1 hb2 hr1 hr2 (by rw [hmod]; decide) hrm
    (by rw [hmod]; exact effaddr_disp32_run h hrip hx g hdisp rex _ hrm 0#8 hbase) hcea f hmem

end KrakenRefinement.Model
