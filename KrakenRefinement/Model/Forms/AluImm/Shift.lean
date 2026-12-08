import KrakenRefinement.Model.Forms.AluImm.Unary
import KrakenRefinement.Model.Forms.AluImm.Rflags
import KrakenRefinement.Model.Forms.AluImm.Rr08

/-!
# Stage C2 (B2 `AluImm`): group 2 (shifts and rotates) on a 64-bit register

* `grp2Chain`, `dispatch_C1_raw`, `dispatch_D1_raw`, `dispatch_D3_raw`, `grp2_exec`: the opcode
  chain of `C0 C1 D0 D1 D2 D3`, the same for each opcode: every ModRM `reg` but 6 selects
  `x86_sal_sar_shl_shr_rcl_rcr_rol_ror` after the lock check;
* `shiftSpec k`: the spec function the handler selects for `reg = k` (rol 0, shl 4, shr 5);
* `shift64_run`: `REX.W C1 /k ib`, `REX.W D1 /k` and `REX.W D3 /k` on a register, for `k` one of
  0, 4, 5, from the spec's result: the register is written, rflags becomes `updFlags` of six bits
  (each the spec's where its undefined mask is clear, see `write_user_rflags_ex`), rip advances.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The opcode chain of group 2 (`C0 C1 D0 D1 D2 D3`). -/
def grp2Chain (pm : proc_mode) (sr tr : BitVec 48) (pf : BitVec 52) (rex op modrm sib : BitVec 8) :
    SailM Unit :=
  if ((_get_modr_m_reg modrm) == 0b000#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_sal_sar_shl_shr_rcl_rcr_rol_ror pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b001#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_sal_sar_shl_shr_rcl_rcr_rol_ror pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b010#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_sal_sar_shl_shr_rcl_rcr_rol_ror pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b011#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_sal_sar_shl_shr_rcl_rcr_rol_ror pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b100#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_sal_sar_shl_shr_rcl_rcr_rol_ror pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b101#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_sal_sar_shl_shr_rcl_rcr_rol_ror pm sr tr pf rex op modrm sib)
  else
  if ((_get_modr_m_reg modrm) == 0b111#3) then (do
      if (0xF0#8 == (_get_prefixes_lck pf)) then x86_fault "(:UD)" else pure ()
      x86_sal_sar_shl_shr_rcl_rcr_rol_ror pm sr tr pf rex op modrm sib)
  else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"

set_option maxRecDepth 4000 in
theorem dispatch_C0_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xC0#8 modrm sib =
      grp2Chain pm sr tr pf rex 0xC0#8 modrm sib := rfl

set_option maxRecDepth 4000 in
theorem dispatch_C1_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xC1#8 modrm sib =
      grp2Chain pm sr tr pf rex 0xC1#8 modrm sib := rfl

set_option maxRecDepth 4000 in
theorem dispatch_D0_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xD0#8 modrm sib =
      grp2Chain pm sr tr pf rex 0xD0#8 modrm sib := rfl

set_option maxRecDepth 4000 in
theorem dispatch_D1_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xD1#8 modrm sib =
      grp2Chain pm sr tr pf rex 0xD1#8 modrm sib := rfl

set_option maxRecDepth 4000 in
theorem dispatch_D3_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xD3#8 modrm sib =
      grp2Chain pm sr tr pf rex 0xD3#8 modrm sib := rfl

theorem grp2_exec (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm ≠ 6#3) :
    grp2Chain pm sr tr pf rex op modrm sib =
      x86_sal_sar_shl_shr_rcl_rcr_rol_ror pm sr tr pf rex op modrm sib := by
  generalize hr : _get_modr_m_reg modrm = r at hreg
  have h8 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by bv_omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [grp2Chain]

/-- The spec function the group-2 handler selects for ModRM `reg = k`. -/
def shiftSpec (k sz : Nat) (a : BitVec 64) (c : BitVec 6) (f : BitVec 32) :
    SailM (BitVec 64 × BitVec 32 × BitVec 32) :=
  if k = 0 then rol_spec sz a c f else if k = 4 then sal_shl_spec sz a c f else shr_spec sz a c f

theorem grp2_sel (r : BitVec 3) (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) (hr : r = BitVec.ofNat 3 k)
    (sz : Nat) (a : BitVec 64) (c : BitVec 6) (f : BitVec 32) :
    (if (BitVec.toNatInt r == ((0 : Nat) : Int)) = true then rol_spec sz a c f
      else if (BitVec.toNatInt r == ((1 : Nat) : Int)) = true then ror_spec sz a c f
      else if (BitVec.toNatInt r == ((2 : Nat) : Int)) = true then rcl_spec sz a c f
      else if (BitVec.toNatInt r == ((3 : Nat) : Int)) = true then rcr_spec sz a c f
      else if (BitVec.toNatInt r == ((4 : Nat) : Int)) = true then sal_shl_spec sz a c f
      else if (BitVec.toNatInt r == ((5 : Nat) : Int)) = true then shr_spec sz a c f
      else if (BitVec.toNatInt r == ((7 : Nat) : Int)) = true then sar_spec sz a c f
      else pure (0#64, Mk_rflagsbits 0#32, Mk_rflagsbits 0#32)) = shiftSpec k sz a c f := by
  subst hr
  rcases hk with rfl | rfl | rfl <;> rfl

omit [SailChoice] in
theorem trunc_zext_a (a : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

omit [SailChoice] in
theorem trunc_mask_res (res : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 8) res)) 128) 64 =
      res := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, sail_mask, trunc, Sail.BitVec.length, hi]

omit [SailChoice] in
theorem count_mask63 (x : BitVec 8) :
    Sail.BitVec.truncate (bits_of_int 63 256 &&& Sail.BitVec.zeroExtend x 256) 6 =
      x.setWidth 6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h63 : (63#6)[i] = true := by revert i; decide
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, bits_of_int_eq, hi, h63]

/-- `REX.W C1 /k ib` on a register (mod = 11), `k` one of rol 0, shl 4, shr 5. -/
theorem shift64_ib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ j ≤ 4, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm ib : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xC1#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some ib)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpec k 8 a (ib.setWidth 6) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 4).setWidth 48)).run σ := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hreg6 : _get_modr_m_reg modrm ≠ 6#3 := by
    rw [hreg]; rcases hk with rfl | rfl | rfl <;> decide
  rw [fde_rex_modrm_run h hrip (fun j hj => hc j (by omega)) hb0 hb1 hb2 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hns, dispatch_C1_raw,
    grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg6]
  have hw := rexw_facts rex hr1 hr2
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hc3 : Canonical (pc + BitVec.ofNat 64 3) := hc 3 (by omega)
  rw [e2, add_to_iptr_off σ pc 3 0 hc3 (by decide) hc3]
  simp only [Nat.add_zero, eq_bits_nat,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 3).setWidth 48) 64 =
      pc + BitVec.ofNat 64 3 from hc3,
    rme_size1_run h hrip hc3 (fun _ => ib) hb3 1 (by decide), run_pure,
    add_to_iptr_off σ pc 3 1 hc3 (by decide) (hc 4 (by omega)), truncate_signExtend_49,
    check_instruction_length_ok 4 (by omega) (canonical_of_offsets hc) (hc 4 (by omega)), is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false, Bool.true_and]
  rw [grp2_sel _ k hk hreg]
  simp only [trunc_zext_a, rbAcc_one, count_mask63, show Int.toNat 8 = 8 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  simp only [trunc_mask_res, Nat.reduceAdd]

/-- `REX.W D1 /k` on a register (mod = 11): count 1. -/
theorem shift64_one_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ j ≤ 3, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xD1#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpec k 8 a 1#6 f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 3).setWidth 48)).run σ := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hreg6 : _get_modr_m_reg modrm ≠ 6#3 := by
    rw [hreg]; rcases hk with rfl | rfl | rfl <;> decide
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hns, dispatch_D1_raw,
    grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg6]
  have hw := rexw_facts rex hr1 hr2
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hc3 : Canonical (pc + BitVec.ofNat 64 3) := hc 3 (by omega)
  rw [e2, add_to_iptr_off σ pc 3 0 hc3 (by decide) hc3]
  have e1 : Sail.BitVec.truncate (bits_of_int 63 256 &&& 1#256) 6 = 1#6 := by
    have := count_mask63 1#8
    rwa [show Sail.BitVec.zeroExtend (1#8) 256 = 1#256 from rfl] at this
  simp only [Nat.add_zero, eq_bits_nat, run_pure, truncate_signExtend_49,
    check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc) hc3, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false, Bool.true_and]
  rw [grp2_sel _ k hk hreg]
  simp only [trunc_zext_a, e1, show Int.toNat 8 = 8 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  simp only [trunc_mask_res]

/-- `REX.W D3 /k` on a register (mod = 11): count from `cl`. -/
theorem shift64_cl_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ j ≤ 3, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xD3#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : k = 0 ∨ k = 4 ∨ k = 5) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpec k 8 a (c.setWidth 6) f).run σ' = .ok (res, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 3).setWidth 48)).run σ := by
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  have hreg6 : _get_modr_m_reg modrm ≠ 6#3 := by
    rw [hreg]; rcases hk with rfl | rfl | rfl <;> decide
  rw [fde_rex_modrm_run h hrip hc hb0 hb1 hb2 (by omega) hr2
    (by decide) (by decide) (by decide) (by decide) (by decide) hns, dispatch_D3_raw,
    grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg6]
  have hw := rexw_facts rex hr1 hr2
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hc3 : Canonical (pc + BitVec.ofNat 64 3) := hc 3 (by omega)
  rw [e2, add_to_iptr_off σ pc 3 0 hc3 (by decide) hc3]
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some c := hcx
  simp only [Nat.add_zero, eq_bits_nat, run_pure, truncate_signExtend_49,
    rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    check_instruction_length_ok 3 (by omega) (canonical_of_offsets hc) hc3, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, hw, Bool.not_false, Bool.true_and]
  rw [grp2_sel _ k hk hreg]
  have ec : (c.setWidth 8).setWidth 6 = c.setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  simp only [trunc_zext_a, count_mask63, ec, show Int.toNat 8 = 8 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl]
  simp only [trunc_mask_res]

end KrakenRefinement.Model.AluImm
