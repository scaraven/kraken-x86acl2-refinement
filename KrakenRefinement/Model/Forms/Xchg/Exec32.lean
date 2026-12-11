import KrakenRefinement.Model.Forms.Xchg.Exec
import KrakenRefinement.Model.Lib.Addr32

/-!
# Stage T1 (`xchg`), model side: `xchg [m], r` at address size 32

`xchg_mem_run67`: `xchg_mem_run` (`Model/Forms/Xchg/Exec.lean`) under a prefix vector with
`adr = 67`; the handler's `p4?` is then `true`, which only changes the effective address (`hea`,
at `p4 = true`); the segment register is the same as at `adr = 0` (`select_segment_register_pf67`).
The same proof with the address-size prefix and `p4` changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32

namespace KrakenRefinement.Model.Xchg

variable [SailChoice]

/-- `xchg_mem_run` at address size 32 (`67`, `p4 = true`): `86`/`87 /r` with a memory `r/m` at `ea` (from `hea`, displacement length `d`), operand size
`sz`: the model reads `sz` bytes at `ea`, reads the `reg` register (`b`), stores the low `sz` bytes
of `b` at the same `ea`, and then writes the loaded value to `reg` (`hw`, on the state after the
store). -/
theorem xchg_mem_run67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm sib : BitVec 8} (hop : op = 0x86#8 ∨ op = 0x87#8)
    (hlck : _get_prefixes_lck pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0x67#8) (sz : Nat) (hsz4 : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0x86#8) rex false pf false false
      false).run σ' = .ok (sz : Int) σ')
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < sz, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < sz, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {b : BitVec 64}
    (hreg : (rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      rex).run σ = .ok b σ)
    {σ2 : XState}
    (hw : (write_rgfi_size (bits_of_int (sz : Int) 4) (reg_index (_get_modr_m_reg modrm) rex 2#2)
      ((rbAcc sz g sz).setWidth 64) rex).run
        { σ with mem := wrN sz σ.mem ea (b.setWidth (8 * sz)) } = .ok () σ2) :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm sib).run σ =
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + d)).setWidth 48)).run σ2 := by
  rw [dispatch_xchg _ _ _ _ _ _ _ hop hlck]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hs8 : sz ≤ 8 := by omega
  have h9 : ¬ ((ash_int (BitVec.toNatInt op) (-4)) = 9) := by rcases hop with rfl | rfl <;> decide
  have h9' : ¬ (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 = 0x9#4) := by
    rcases hop with rfl | rfl <;> decide
  have h90 : (op == 0x90#8) = false := by rcases hop with rfl | rfl <;> decide
  simp only [x86_xchg, h90, Bool.false_and, Bool.false_eq_true, ↓reduceIte, run_bind, hsz,
    select_segment_register_pf67 hseg hadr, hadr, beq_iff_eq, h9, h9', Int.toNat_natCast]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    hea, alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    BitVec.reduceBEq, Rep.rme_sizeN_run h hrip sz hsz4 hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, hreg, Rmw.trunc_ze_rbAcc sz hs8]
  simp only [x86_operand_to_reg_mem, hm3, Bool.false_eq_true, ↓reduceIte,
    alignment_checking_enabled_p_run h, Bool.and_false, run_bind, run_pure,
    zeroExtend128_256, Rep.wme_sizeN_run h hrip sz hsz4 hcea _ (seg_ok _),
    Rmw.ze128_setWidth sz hs8, hw]

end KrakenRefinement.Model.Xchg
