import KrakenRefinement.Model.Sib
import KrakenRefinement.Model.Dispatch

/-!
# Model step: `mov [base + index*scale + disp8/disp32], r64` (REX.W 89 /r, mod = 01/10, SIB)

The SIB counterpart of Forms/MovStore: covers `mov [rsp + disp], r64`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

/-- Shared part of the two SIB displacement forms (cf. `mov_store_core`). -/
theorem mov_store_sib_core {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {n : Nat} (hn : n ≤ 4)
    (hc : ∀ k ≤ 4 + n, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm sib : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x89#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some sib)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hrm : _get_modr_m_r_m modrm = 4#3) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 4).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 7, Canonical (ea + BitVec.ofNat 64 k)) {v : BitVec 64}
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (4 + n)),
               mem := wr64 σ.mem ea v } := by
  have hs : x86_decode_sib_p modrm false = true := by
    have : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
    simp [x86_decode_sib_p, hrm, this]
  rw [fde_rex_modrm_sib_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 hb2 hb3 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hs, dispatch_89]
  have hw := rexw_facts rex hr1 hr2
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := by simpa using hc 0 (by omega)
  have hc4 : Canonical (pc + BitVec.ofNat 64 4) := hc 4 (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (4 + n)) := hc (4 + n) (Nat.le_refl _)
  have en : Sail.BitVec.zeroExtend (bits_of_int (n : Int) 3) 48 = BitVec.ofNat 48 n := by
    rw [bits_of_int_natCast]; apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  have ev : (Sail.BitVec.zeroExtend v 128).setWidth 64 = v := by
    simp [Sail.BitVec.zeroExtend]
  simp only [run_bind, pfOf_lck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    x86_mov_op_en_mr, select_operand_size_rexw hw, Bool.and_false,
    show ((8 : Int)).toNat = 8 from rfl, rgfi_size8_run, hsrc, hm3, pfOf_adr, hea,
    select_segment_register_pfOf]
  generalize hs : (if ((_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      _get_modr_m_r_m modrm == 5#3 || (!false && (_get_modr_m_r_m modrm == 4#3 &&
      _get_sib_base sib == 4#3) || (_get_modr_m_mod modrm == 1#2 || _get_modr_m_mod modrm == 2#2) &&
      (_get_modr_m_r_m modrm == 4#3 && _get_sib_base sib == 5#3))) = true then 2 else 3) = seg
  have hseg : (seg == 4 || seg == 5) = false := by subst hs; split <;> rfl
  simp only [en, add_to_iptr_off σ pc 4 n hc4 (by omega) hcn,
    check_instruction_length_ok (4 + n) (by omega) hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, x86_operand_to_reg_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false,
    run_pure, wme_size8_run h hrip hcea seg hseg, ev]
  rw [write_iptr_run (σ := { σ with mem := wr64 σ.mem ea v }) hcn h.log_register_writes]

/-- `mov [base + index*scale + disp8], r64`: REX.W 89, mod = 01, r/m = 100, SIB, one
displacement byte. -/
theorem mov_store_sib_disp8_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 5, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm sib d : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x89#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some sib)
    (hb4 : σ.mem[memKey (pc + BitVec.ofNat 64 4)]? = some d)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 1#2)
    (hrm : _get_modr_m_r_m modrm = 4#3) {base idx v : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sib) rex 0#2)) = some base)
    (hidx : SibIndex σ.regs rex sib idx)
    (hcea : ∀ k ≤ 7, Canonical (base + (idx <<< (_get_sib_scale sib).toNat) + d.signExtend 64 + BitVec.ofNat 64 k))
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 5),
               mem := wr64 σ.mem (base + (idx <<< (_get_sib_scale sib).toNat) + d.signExtend 64) v } :=
  mov_store_sib_core h hrip (n := 1) (by omega) hc hb0 hb1 hb2 hb3 hr1 hr2 (by rw [hmod]; decide)
    hrm (by rw [hmod, hrm]; exact effaddr_sib_disp8_run h hrip (hc 4 (by omega)) hb4 rex sib hbase hidx)
    hcea hsrc

/-- `mov [base + index*scale + disp32], r64`: REX.W 89, mod = 10, r/m = 100, SIB, four
displacement bytes. -/
theorem mov_store_sib_disp32_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 8, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm sib : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x89#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some sib) (g : Nat → BitVec 8)
    (hdisp : ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 k)]? = some (g k))
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 2#2)
    (hrm : _get_modr_m_r_m modrm = 4#3) {base idx v : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_sib_base sib) rex 0#2)) = some base)
    (hidx : SibIndex σ.regs rex sib idx)
    (hcea : ∀ k ≤ 7, Canonical (base + (idx <<< (_get_sib_scale sib).toNat) + (rbAcc 4 g 4).signExtend 64 + BitVec.ofNat 64 k))
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some v) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 8),
               mem := wr64 σ.mem (base + (idx <<< (_get_sib_scale sib).toNat) + (rbAcc 4 g 4).signExtend 64) v } := by
  have hx : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 k) := by
    intro k hk
    have := hc (4 + k) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact mov_store_sib_core h hrip (n := 4) (by omega) hc hb0 hb1 hb2 hb3 hr1 hr2
    (by rw [hmod]; decide) hrm
    (by rw [hmod, hrm]; exact effaddr_sib_disp32_run h hrip hx g hdisp rex sib hbase hidx) hcea hsrc

end KrakenRefinement.Model
