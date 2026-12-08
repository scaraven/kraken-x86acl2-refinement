import KrakenRefinement.Model.Forms.NarrowMem.Movzx
import KrakenRefinement.Model.Forms.AluImm.Rr08

/-!
# E4 `ExtMisc`, model side: `movsx` (`0F BE /r`, `0F BF /r`) and `movsxd` (`63 /r`)
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.ExtMisc

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_BE (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xBE#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_movsx pm sr tr pf rex 0xBE#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_BF (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xBF#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_movsx pm sr tr pf rex 0xBF#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_63 (sr tr pf rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x63#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_movsxd .Mode_64bit sr tr pf rex 0x63#8 modrm sib) := rfl

omit [SailChoice] in
theorem join1_access {n : Nat} (x : BitVec n) (k : Nat) (hk : k < n) :
    (BitVec.join1 [BitVec.access x k]).getLsbD 0 = x.getLsbD k := by
  simp only [BitVec.join1, BitVec.access, BitVec.getLsbD_cast]
  simp [hk]

/-- `signed_bitslice x 0 w` with `w` above the width of `x` sign-extends. -/
theorem signed_bitslice_run {n m : Nat} (hn : 1 < n) (hm : 0 < m) (x : BitVec n) (w : Int)
    (hw : w = ((m + n : Nat) : Int)) (σ : XState) :
    (signed_bitslice x 0 w).run σ = .ok ((x.signExtend (m + n)).cast (by subst hw; omega)) σ := by
  subst hw
  have h1 : (0 + ((m + n : Nat) : Int) ≤b ((BitVec.length x : Nat) : Int)) = false := by
    simp [BitVec.length]; omega
  have h2 : (0 <b ((BitVec.length x : Nat) : Int) - 1) = true := by
    simp [BitVec.length]; omega
  simp only [signed_bitslice, h1, h2, Bool.false_eq_true, ↓reduceIte]
  simp only [BitVec.length, show (0 : Int) < ((m + n : Nat) : Int) by omega, decide_true,
    Bool.and_true, Int.le_refl, ge_iff_le, Nat.zero_le]
  refine Eq.trans (b := .ok _ σ) rfl ?_
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Int.toNat_natCast] at hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.replicateBits,
    BitVec.getLsbD_replicate, BitVec.getLsbD_cast, BitVec.getLsbD_signExtend]
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, List.length_singleton,
    Int.toNat_zero]
  have e1 : (n - 1 : Int).toNat = n - 1 := by omega
  have e2 : ((m + n : Nat) : Int).toNat = m + n := by omega
  simp only [e1, e2, show n - 1 - 0 + 1 = n by omega, Nat.zero_add]
  by_cases h8 : i < n
  · simp [h8, show i < m + n by omega]
  · have key : ∀ j : Nat, j = n - 1 →
        (BitVec.join1 [BitVec.access x j]).getLsbD 0 = x.getLsbD (n - 1) := by
      rintro j rfl; exact join1_access x (n - 1) (by omega)
    have e3 : (0 + ((m + n : Nat) : Int) - (n : Int)).toNat = m := by omega
    simp only [h8, ↓reduceIte, Nat.mod_one, key _ (by omega), e3,
      BitVec.msb_eq_getLsbD_last, show i - n < 1 * m by omega, decide_true, Bool.true_and]

/-- The value `x86_movsx` writes: the source (`8 * rms` bits of `v`) sign-extended to the operand
size (32 bits, then zero-extended to 64, without REX.W; 64 bits with it). -/
def sxVal (rms : Nat) (W : Bool) (v : BitVec 512) : BitVec 64 :=
  if W then (if rms = 1 then (v.setWidth 8).signExtend 64 else (v.setWidth 16).signExtend 64)
  else ((if rms = 1 then (v.setWidth 8).signExtend 32 else (v.setWidth 16).signExtend 32).setWidth
    64)

theorem movsx_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat) (hn : n ≤ 4)
    (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8} {W : Bool}
    (hw : logbitp_bits 3 rex = W)
    (op : BitVec 8) (hop : op = 0xBE#8 ∨ op = 0xBF#8) (rms : Nat)
    (hrms : (if (op == 0xBE#8) = true then (1 : Int) else 2).toNat = rms)
    {v : BitVec 512} {a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 rms true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ) :
    (x86_movsx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op modrm
        sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          (sxVal rms W v)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  simp only [x86_movsx, run_bind, select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq,
    hrms, hrd _ (seg_ok _), en, add_to_iptr_off σ pc L n hcL (by omega) hcn,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true, ↓reduceIte]
  have hlog := h.log_register_writes
  have hip : ∀ σ' : XState, σ'.regs.get? .log_register_writes = some false →
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + n)).setWidth 48)).run σ' =
        .ok () { σ' with regs := σ'.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)) } :=
    fun σ' hl => write_iptr_run hcn hl
  have hlog' : ∀ q x, (gprSet σ.regs q x).get? .log_register_writes = some false := fun q x => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  rcases hop with rfl | rfl <;> cases W <;> subst hrms
  · simp only [select_operand_size_norexw hw hopr, run_bind, BitVec.reduceBEq, ↓reduceIte,
      signed_bitslice_run (n := 8) (m := 24) (by decide) (by decide) _ (ash_left_int 4 3) rfl,
      run_pure, write_rgfi_size4_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    congr 4
    dsimp only
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sxVal, sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]
  · simp only [select_operand_size_rexw hw, run_bind, BitVec.reduceBEq, ↓reduceIte,
      signed_bitslice_run (n := 8) (m := 56) (by decide) (by decide) _ (ash_left_int 8 3) rfl,
      run_pure, write_rgfi_size8_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    congr 4
    dsimp only
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sxVal, sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]
  · simp only [select_operand_size_norexw hw hopr, run_bind, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true,
      signed_bitslice_run (n := 16) (m := 16) (by decide) (by decide) _ (ash_left_int 4 3) rfl,
      run_pure, write_rgfi_size4_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    congr 4
    dsimp only
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sxVal, sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]
  · simp only [select_operand_size_rexw hw, run_bind, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true,
      signed_bitslice_run (n := 16) (m := 48) (by decide) (by decide) _ (ash_left_int 8 3) rfl,
      run_pure, write_rgfi_size8_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    congr 4
    dsimp only
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [sxVal, sail_mask, Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]

/-- `REX.W 63 /r` after decode (`movsxd r64, r/m32`): the operand read `hrd` at size 4 consumes
`n` displacement bytes and yields `v`; the destination gets the low 32 bits of `v`,
sign-extended to 64. -/
theorem movsxd_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4)
    (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true) {v : BitVec 512} {a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (v, (n : Int), a) σ) :
    (x86_movsxd .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0x63#8
        modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
          ((v.setWidth 32).signExtend 64)).insert .rip (pc + BitVec.ofNat 64 (L + n)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hlog := h.log_register_writes
  have hsz : (select_operand_size .Mode_64bit false rex true pf false false false).run σ =
      .ok 4 σ := by simp [select_operand_size, in_64bit_mode, hw]
  simp only [x86_movsxd, run_bind, hsz, select_segment_register_pf hseg hadr, hadr,
    BitVec.reduceBEq, show (4 : Int).toNat = 4 from rfl, hrd _ (seg_ok _), en,
    add_to_iptr_off σ pc L n hcL (by omega) hcn, check_instruction_length_ok (L + n) hLn hc0 hcn,
    is_some, Bool.false_eq_true, ↓reduceIte, hw, Int.reduceBEq,
    write_rgfi_size8_run _ _ _ hlog]
  refine (write_iptr_run hcn (by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)).trans ?_
  congr 4
  dsimp only
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,
    BitVec.getLsbD_signExtend]

end KrakenRefinement.Model.ExtMisc
