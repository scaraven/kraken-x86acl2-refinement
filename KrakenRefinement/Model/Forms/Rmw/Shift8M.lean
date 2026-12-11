import KrakenRefinement.Model.Forms.Rmw.Shift

/-!
# Stage S4 (read-modify-write), model side: group 2 on a byte in memory

The byte twins (`C0`, `D0`, `D2`, operand size 1) of `rmw_grp2_ib_run`, `rmw_grp2_one_run`,
`rmw_grp2_cl_run` (`Rmw/Shift.lean`): the handler reads one byte at `ea`, then the count (the
imm8 after the displacement, the constant 1, or `cl`) masked to 5 bits (the byte operand
disables the REX.W mask), runs `shiftSpecX k 1`, writes the flags and then the result's low byte
back at the same `ea`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Shift2

namespace KrakenRefinement.Model.Rmw

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_D2_raw (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xD2#8 modrm sib =
      grp2Chain pm sr tr pf rex 0xD2#8 modrm sib := rfl

/-- `C0 /k ib` with a memory operand at `ea`, operand size 1. -/
theorem rmw_grp2b_ib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d + 1 ≤ 15)
    (hc : ∀ k ≤ L + d + 1, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (hlck : _get_prefixes_lck pf = 0)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hnr : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < 1, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < 1, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {ib : BitVec 8} (hib : σ.mem[memKey (pc + BitVec.ofNat 64 (L + d))]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 1 ((rbAcc 1 g 1).setWidth 64)
      (Sail.BitVec.truncate (bits_of_int 31 256 &&& Sail.BitVec.zeroExtend ib 256) 6)
      f).run σ' = .ok (res, out, undef) σ') :
    WurStore (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0xC0#8 modrm sib) σ f out undef
      (wrN 1 σ.mem ea (res.setWidth (8 * 1))) (pc + BitVec.ofNat 64 (L + d + 1)) := by
  obtain ⟨c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, hw⟩ := write_user_rflags_ex out undef hf
  refine ⟨c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, ?_⟩
  rw [dispatch_C0_raw, grp2_exec _ _ _ _ _ _ _ _ hlck (digit_ne6 hk hreg)]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hsz : ∀ σ', (select_operand_size .Mode_64bit true rex false pf false false false).run σ' =
      .ok ((1 : Nat) : Int) σ' := fun _ => rfl
  have hs8 : 1 ≤ 8 := by omega
  simp only [run_bind, x86_sal_sar_shl_shr_rcl_rcr_rol_ror, BitVec.reduceBEq,
    Bool.or_self, Bool.true_or, hsz, select_segment_register_pf hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, effaddr_imm_irrel false _ rex _ _ sib _ hnr, hea,
    alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    Rep.rme_sizeN_run h hrip 1 (by decide) hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcd : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d + 1)) := hc (L + d + 1) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  have hcm : (if (!true && logbitp_bits 3 rex) = true then (63 : Int) else 31) = 31 := rfl
  have h1 : UserMode64 ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState) :=
    h.of_regs (fun _ hk => get?_insert_ne (Model.not_tracked_ne hk).1.symm) hf
      Std.ExtDHashMap.get?_insert_self (updFlags_mask ..).symm
  simp only [show eq_bits_nat (192#8) 208 = false from rfl, show eq_bits_nat (192#8) 209 = false from rfl,
    show eq_bits_nat (192#8) 210 = false from rfl, show eq_bits_nat (192#8) 211 = false from rfl,
    show eq_bits_nat (192#8) 192 = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcd, eq_bits_nat,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + d)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + d) from hcd,
    rme_size1_run h hrip hcd (fun _ => ib) hib 1 (by decide), rbAcc_one,
    ↓reduceIte, run_bind,
    add_to_iptr_off σ pc (L + d) 1 hcd (by decide) hcn, truncate_signExtend_49,
    check_instruction_length_ok (L + d + 1) hL hc0 hcn, is_some, Bool.false_eq_true,
    readReg_run hf, hcm]
  rw [grp2_selX _ k hk hreg]
  have hrip1 : ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState).regs.get? .rip = some pc := by
    rw [get?_insert_ne (by decide)]; exact hrip
  have ht := trunc_ze_rbAcc 1 hs8 g
  rw [rbAcc_one] at ht
  simp only [rbAcc_one] at hspec
  simp only [ht, hspec, hw, x86_operand_to_reg_mem, hm3,
    alignment_checking_enabled_p_run h1, Bool.and_false, run_pure, run_bind, Bool.false_eq_true,
    ↓reduceIte, zeroExtend128_256, Rep.wme_sizeN_run h1 hrip1 1 (by decide) hcea _ (seg_ok _),
    mask_trunc_val 1 hs8]

/-- `D0 /k` (count 1) with a memory operand at `ea`, operand size 1. -/
theorem rmw_grp2b_one_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (hlck : _get_prefixes_lck pf = 0)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < 1, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < 1, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 1 ((rbAcc 1 g 1).setWidth 64)
      (Sail.BitVec.truncate (bits_of_int 31 256 &&& 1#256) 6)
      f).run σ' = .ok (res, out, undef) σ') :
    WurStore (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0xD0#8 modrm sib) σ f out undef
      (wrN 1 σ.mem ea (res.setWidth (8 * 1))) (pc + BitVec.ofNat 64 (L + d)) := by
  obtain ⟨c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, hw⟩ := write_user_rflags_ex out undef hf
  refine ⟨c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, ?_⟩
  rw [dispatch_D0_raw, grp2_exec _ _ _ _ _ _ _ _ hlck (digit_ne6 hk hreg)]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hsz : ∀ σ', (select_operand_size .Mode_64bit true rex false pf false false false).run σ' =
      .ok ((1 : Nat) : Int) σ' := fun _ => rfl
  have hs8 : 1 ≤ 8 := by omega
  simp only [run_bind, x86_sal_sar_shl_shr_rcl_rcr_rol_ror, BitVec.reduceBEq,
    Bool.or_self, Bool.or_true, Bool.true_or, hsz, select_segment_register_pf hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea,
    alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    Rep.rme_sizeN_run h hrip 1 (by decide) hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  have hcm : (if (!true && logbitp_bits 3 rex) = true then (63 : Int) else 31) = 31 := rfl
  have h1 : UserMode64 ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState) :=
    h.of_regs (fun _ hk => get?_insert_ne (Model.not_tracked_ne hk).1.symm) hf
      Std.ExtDHashMap.get?_insert_self (updFlags_mask ..).symm
  simp only [show eq_bits_nat (208#8) 208 = true from rfl, ↓reduceIte]
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn, eq_bits_nat, run_pure,
    ↓reduceIte, run_bind, truncate_signExtend_49,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    readReg_run hf, hcm]
  rw [grp2_selX _ k hk hreg]
  have hrip1 : ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState).regs.get? .rip = some pc := by
    rw [get?_insert_ne (by decide)]; exact hrip
  simp only [trunc_ze_rbAcc 1 hs8, hspec, hw, x86_operand_to_reg_mem, hm3,
    alignment_checking_enabled_p_run h1, Bool.and_false, run_pure, run_bind, Bool.false_eq_true,
    ↓reduceIte, zeroExtend128_256, Rep.wme_sizeN_run h1 hrip1 1 (by decide) hcea _ (seg_ok _),
    mask_trunc_val 1 hs8]

/-- `D2 /k` (count `cl`) with a memory operand at `ea`, operand size 1. -/
theorem rmw_grp2b_cl_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hd : d ≤ 4) (hL : L + d ≤ 15)
    (hc : ∀ k ≤ L + d, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex modrm sib : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0) (hlck : _get_prefixes_lck pf = 0)
    (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (k : Nat) (hk : Digit k) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (d : Int)) σ)
    (hcea : ∀ k < 1, Canonical (ea + BitVec.ofNat 64 k)) (g : Nat → BitVec 8)
    (hmem : ∀ k < 1, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (g k))
    {cx : BitVec 64} (hcx : gprGet? σ.regs .rcx = some cx)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpecX k 1 ((rbAcc 1 g 1).setWidth 64)
      (Sail.BitVec.truncate (bits_of_int 31 256 &&& Sail.BitVec.zeroExtend (cx.setWidth 8) 256) 6)
      f).run σ' = .ok (res, out, undef) σ') :
    WurStore (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0xD2#8 modrm sib) σ f out undef
      (wrN 1 σ.mem ea (res.setWidth (8 * 1))) (pc + BitVec.ofNat 64 (L + d)) := by
  obtain ⟨c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, hw⟩ := write_user_rflags_ex out undef hf
  refine ⟨c, p, a, z, s, o, cs, hc1, hp1, ha1, hz1, hs1, ho1, ?_⟩
  rw [dispatch_D2_raw, grp2_exec _ _ _ _ _ _ _ _ hlck (digit_ne6 hk hreg)]
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hsz : ∀ σ', (select_operand_size .Mode_64bit true rex false pf false false false).run σ' =
      .ok ((1 : Nat) : Int) σ' := fun _ => rfl
  have hs8 : 1 ≤ 8 := by omega
  simp only [run_bind, x86_sal_sar_shl_shr_rcl_rcr_rol_ror, BitVec.reduceBEq,
    Bool.or_self, Bool.or_true, hsz, select_segment_register_pf hseg hadr, hadr]
  simp only [x86_operand_from_modr_m_and_sib_bytes, run_bind, hm3, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, hea,
    alignment_checking_enabled_p_run h, Bool.and_false, run_pure,
    Rep.rme_sizeN_run h hrip 1 (by decide) hcea g hmem _ (seg_ok _)]
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + d)) := hc (L + d) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show d < 8 by omega)
  have hcm : (if (!true && logbitp_bits 3 rex) = true then (63 : Int) else 31) = 31 := rfl
  have h1 : UserMode64 ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState) :=
    h.of_regs (fun _ hk => get?_insert_ne (Model.not_tracked_ne hk).1.symm) hf
      Std.ExtDHashMap.get?_insert_self (updFlags_mask ..).symm
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some cx := hcx
  simp only [show eq_bits_nat (210#8) 208 = false from rfl, show eq_bits_nat (210#8) 209 = false from rfl,
    show eq_bits_nat (210#8) 210 = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  simp only [en, add_to_iptr_off σ pc L d hcL (by omega) hcn, eq_bits_nat, run_pure,
    rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    ↓reduceIte, run_bind, truncate_signExtend_49,
    check_instruction_length_ok (L + d) hL hc0 hcn, is_some, Bool.false_eq_true,
    readReg_run hf, hcm]
  rw [grp2_selX _ k hk hreg]
  have hrip1 : ({ σ with
      regs := σ.regs.insert .rflags (updFlags f c p a z s o)
      choiceState := cs } : XState).regs.get? .rip = some pc := by
    rw [get?_insert_ne (by decide)]; exact hrip
  simp only [trunc_ze_rbAcc 1 hs8, hspec, hw, x86_operand_to_reg_mem, hm3,
    alignment_checking_enabled_p_run h1, Bool.and_false, run_pure, run_bind, Bool.false_eq_true,
    ↓reduceIte, zeroExtend128_256, Rep.wme_sizeN_run h1 hrip1 1 (by decide) hcea _ (seg_ok _),
    mask_trunc_val 1 hs8]

end KrakenRefinement.Model.Rmw
