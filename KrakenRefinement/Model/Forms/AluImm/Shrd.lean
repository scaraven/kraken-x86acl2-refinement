import KrakenRefinement.Model.Forms.AluImm.ShiftSpec
import KrakenRefinement.Model.Lib.Setcc

/-!
# Stage C2 (B2 `AluImm`): `shrd r64, r64, cl` (`REX.W 0F AD /r`)

* `shrd64_spec_*`: `shrd_spec 8 a b c f` for a count `c : BitVec 6` of 0, 1 and at least 2: the
  result is the low 64 bits of `(b ++ a) >>> c` (`shrdRes`), the result is never undefined (the
  count is below 64); CF is `a`'s bit `c - 1`, OF is defined only for count 1, AF is undefined.
* `shrd64_exec_run`: the two-byte handler on a register (mod = 11, REX.W), after the one-byte
  stage (`L` bytes up to and including `0F`), the count read from `cl` and masked to 6 bits;
* `shrd64_step`: `REX.W 0F AD /r` from the fetch.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The low 64 bits of `(b ++ a) >>> c`. -/
def shrdRes (a b : BitVec 64) (c : Nat) : BitVec 64 := ((b ++ a) >>> c).setWidth 64

/-- The flags `shrd` writes for count 1: CF, OF and the result's PF ZF SF. -/
def shrdFlags1 (f : BitVec 32) (cf o : Bool) (r : BitVec 64) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf
    (_update_rflagsbits_of (_update_rflagsbits_cf f (bool_to_bits cf)) (bool_to_bits o))
      (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
    (bool_to_bits (r == 0))) (bool_to_bits r.msb)

omit [SailChoice] in
theorem bits_xor_ite (p q : Bool) :
    bits_of_int (if (bool_to_bits p == bool_to_bits q) = true then 0 else 1) 1 =
      bool_to_bits (p != q) := by
  cases p <;> cases q <;> decide

omit [SailChoice] in
theorem shrd_hi (b : BitVec 64) :
    bits_of_int (ash_left_int (BitVec.toNatInt b) 64) 128 = (b.setWidth 128) <<< 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [ash_left_int, bits_of_int_eq, BitVec.toNatInt, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
  have hb := b.isLt
  generalize b.toNat = x at hb ⊢
  have e : (2 : Int) ^ ((64 : Nat) : Int).toNat = ((2 ^ 64 : Nat) : Int) := by simp
  change (Int.ofNat x * (2 : Int) ^ ((64 : Nat) : Int).toNat % ((2 ^ 128 : Nat) : Int)).toNat = _
  rw [e, Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 128)]

omit [SailChoice] in
/-- The model's `src_dst` is `b ++ a`. -/
theorem shrd_srcdst (a b : BitVec 64) :
    (bits_of_int (ash_left_int (BitVec.toNatInt b) 64) 128 ||| Sail.BitVec.zeroExtend a 128) =
      b ++ a := by
  rw [shrd_hi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, Sail.BitVec.zeroExtend]
  by_cases h : i < 64
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge a i (by omega), show i - 64 < 128 by omega]

omit [SailChoice] in
theorem shrd_res (a b : BitVec 64) (c : BitVec 6) :
    bits_of_int (ash_int (BitVec.toNatInt (b ++ a))
      (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 65))) 64 = shrdRes a b c.toNat := by
  have hc64 : c.toNat < 64 := c.isLt
  have ht : BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 65) = -(c.toNat : Int) := by
    simp only [bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toInt_ofInt]
    simp only [Int.bmod]; split <;> omega
  rw [ht, shrdRes]
  simp only [ash_int, bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast]
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : c.toNat = 0
  · simp only [h0, Int.natCast_zero, Int.neg_zero, beq_self_eq_true, ↓reduceIte,
      BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
    rw [← Int.natCast_emod, Int.toNat_natCast]
  · have h1 : (-(c.toNat : Int) == 0) = false := by simp; omega
    have h2 : (-(c.toNat : Int) >b 0) = false := by simp
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.neg_neg, Sail.Int.shiftr]
    rw [iterate_div2, show ((2 : Int) ^ c.toNat) = ((2 ^ c.toNat : Nat) : Int) by simp,
      ← Int.natCast_ediv, BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, ← Int.natCast_emod, Int.toNat_natCast]

theorem shrd64_spec_zero (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shrd_spec 8 a b 0#6 f).run σ = .ok (shrdRes a b 0, false, f, 0#32) σ := by
  simp only [shrd_spec, shrd_spec_64, shrd_srcdst, shrd_res, show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure]
  rfl

theorem shrd64_spec_one (a b : BitVec 64) (f : BitVec 32) (σ : XState) :
    (shrd_spec 8 a b 1#6 f).run σ = .ok (shrdRes a b 1, false,
      shrdFlags1 f (a.getLsbD 0) (a.msb != (shrdRes a b 1).msb) (shrdRes a b 1), afMask) σ := by
  simp only [shrd_spec, shrd_spec_64, shrd_srcdst, shrd_res, show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_00, logbit_63, pf_spec64_run, zf_spec_toNat,
    sf_spec64_eq, bits_xor_ite]
  rfl

theorem shrd64_spec_ge2 (a b : BitVec 64) (c : BitVec 6) (hc : 2 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shrd_spec 8 a b c f).run σ = .ok (shrdRes a b c.toNat, false,
      shiftFlags f (a.getLsbD (c.toNat - 1)) (shrdRes a b c.toNat), afOfMask) σ := by
  have hc64 : c.toNat < 64 := c.isLt
  have hgt : (BitVec.toNatInt c >b 64) = false := by simp [BitVec.toNatInt]; omega
  simp only [shrd_spec, shrd_spec_64, shrd_srcdst, shrd_res, hgt]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h64 : ((c.toNat : Int) ≤ 64) := by omega
  simp only [h64, decide_true, ↓reduceIte, run_bind,
    bitslice_run a ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec64_run, Int.toNat_natCast, zf_spec_toNat', sf_spec64_eq, run_pure]
  rfl

/-! ## The handler -/

set_option maxRecDepth 4000 in
theorem dispatch_AD (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xAD#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_shld_shrd pm sr tr pf rex 0xAD#8 modrm sib) := rfl

omit [SailChoice] in
theorem shrd_op_facts (pn : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit 0xAD#8 (pfOf 15#8 pn)) 0xAD#8 =
      true := by
  revert pn; decide

/-- `REX.W 0F AD /r` on a register (mod = 11), after the one-byte stage (`L` bytes up to and
including `0F`, prefix count `pn`). -/
theorem shrd64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 2 ≤ 15)
    (hc : ∀ k ≤ L + 2, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm : BitVec 8}
    (hw : logbitp_bits 3 rex = true)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some 0xAD#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shrd_spec 8 a b (c.setWidth 6) fl).run σ' = .ok (res, false, out, undef) σ') :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rex 0x0F#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 2)).setWidth 48)).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  have hmp := shrd_op_facts pn
  have hns : x86_decode_sib_p modrm false = false := by
    simp [x86_decode_sib_p, hmod]
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hns, show L + 1 + 1 = L + 2 by omega,
    dispatch_AD, pfOf_lck, x86_shld_shrd, hmod, select_operand_size_rexw hw,
    check_range_run 2 8 8 (by decide) (by decide), select_segment_register_pfOf, Bool.or_false]
  simp +decide only [operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hdst, ↓reduceIte,
    run_pure, run_bind]
  have hz : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := by decide
  have hcx' : gprGet? σ.regs (regOfIdx 1#4) = some c := hcx
  have ec : (c.setWidth 8).setWidth 6 = c.setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  have hres : bits_of_int (BitVec.toNatInt res) 64 = res := by
    simp [bits_of_int_eq, BitVec.toNatInt]
  simp only [hz, add_to_iptr_off σ pc (L + 2) 0 hcL2 (by decide) (by simpa using hcL2),
    Nat.add_zero, rgfi_size8_run, hsrc, rr08_low_run 1#4 rex σ (Or.inr (by decide)), hcx',
    check_instruction_length_ok (L + 2) hL hc0 hcL2, is_some, Bool.false_eq_true, ↓reduceIte,
    run_bind, run_pure, readReg_run hf, hw, trunc_zext_a, count_mask63, ec,
    show Int.toNat 8 = 8 from rfl, hspec, hres]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((8 : Nat) : Int) = 8 from rfl, trunc_mask_res]

/-- `REX.W 0F AD /r` on a register (mod = 11) from the fetch: count `cl`. -/
theorem shrd64_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex modrm : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x0F#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some 0xAD#8)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some modrm)
    (hr1 : 0x48 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F) (hmod : _get_modr_m_mod modrm = 3#2)
    {fl : BitVec 32} (hf : σ.regs.get? .rflags = some fl) {a b c : BitVec 64}
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some b)
    (hcx : gprGet? σ.regs .rcx = some c)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shrd_spec 8 a b (c.setWidth 6) fl).run σ' = .ok (res, false, out, undef) σ') :
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2) res rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 4).setWidth 48)).run σ := by
  rw [fde_rex_plain_run h hrip (fun k hk => hc k (by omega)) hb0 hb1 (by omega) hr2 (by decide)
    (by decide) (by decide) (by decide) (by decide), dispatch_0F]
  exact shrd64_exec_run h hrip 2 (by decide) hc 1#4 (rexw_facts rex hr1 hr2) hb2 hb3 hmod hf hdst
    hsrc hcx hspec

end KrakenRefinement.Model.AluImm
