import KrakenRefinement.Model.Forms.AluImm.Shift32
import KrakenRefinement.Model.Forms.AluImm.AluRI8
import KrakenRefinement.Model.Forms.AluImm.AluSpec8

/-!
# Stage C2 (B2 `AluImm`): `shl`/`shr` on a low-byte register (group 2 at operand size 1)

* `shl8_spec_*`, `shr8_spec_*`: `sal_shl_spec_8` and `shr_spec_8` (through `shiftSpec k 1` on a
  zero-extended byte `x`) for a count `c : BitVec 6` of 0, 1, 2..7 and at least 8 (the handler
  masks the count to 5 bits, so counts 8..31 occur). For counts of at least 8 the model leaves CF,
  AF and OF undefined (`cfAfOfMask`) and writes PF/ZF/SF of the result (`pzsFlags8`).
* `shift8_ib_exec_run`, `shift8_one_exec_run`: `[REX] C0 /k ib` and `[REX] D0 /k` (shl 4, shr 5)
  with mod = 11 after decode, on a low-byte register (`hi`: the model's `rgfi_size 1` reads the
  low byte);
* `wur_write1_run`: after `write_user_rflags`, the size-1 register write is the size-8 write of
  the merged register (`mergeLow8`), so the 64-bit post lemma applies.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- The flags `shl`/`shr` write at 8 bits for a count from 1 to 7: CF and the result's PF ZF SF. -/
def shiftFlags8 (f : BitVec 32) (cf : Bool) (r : BitVec 8) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf
    (_update_rflagsbits_cf f (bool_to_bits cf)) (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)))
    (bool_to_bits (r == 0))) (bool_to_bits r.msb)

/-- The flags `shl`/`shr` write at 8 bits for a count of at least 8: the result's PF ZF SF. -/
def pzsFlags8 (f : BitVec 32) (r : BitVec 8) : BitVec 32 :=
  _update_rflagsbits_sf (_update_rflagsbits_zf (_update_rflagsbits_pf f
    (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0))) (bool_to_bits (r == 0)))
    (bool_to_bits r.msb)

/-- The undefined mask with CF, AF and OF set. -/
def cfAfOfMask : BitVec 32 :=
  _update_rflagsbits_of
    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1) 1#1) 1#1

omit [SailChoice] in
theorem trunc_setWidth8 (x : BitVec 8) : Sail.BitVec.truncate (x.setWidth 64) 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.truncate]

omit [SailChoice] in
theorem shl_res8 (a : BitVec 8) (c : BitVec 6) :
    bits_of_int (ash_left_int (BitVec.toNatInt a) (BitVec.toNatInt c).toNat) 8 =
      a <<< c.toNat := by
  simp only [ash_left_int, bits_of_int_eq, BitVec.toNatInt]
  apply BitVec.eq_of_toNat_eq
  have e : ((2 : Int) ^ ((c.toNat : Int))) = ((2 ^ c.toNat : Nat) : Int) := by
    change (2 : Int) ^ (((c.toNat : Nat) : Int).toNat) = _
    simp
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt, Int.ofNat_eq_natCast,
    Int.toNat_natCast]
  rw [e, ← Int.natCast_mul]
  norm_cast

theorem pf_spec8_run (r : BitVec 8) (σ : XState) :
    (pf_spec8 r).run σ = .ok (bool_to_bits (bitCount (r.toNat % 256) % 2 == 0)) σ := by
  simp only [pf_spec8, logbitp_int, run_bind, run_pure]
  rw [← pf8_eq]
  rfl

omit [SailChoice] in
theorem zf_spec8_toNat (r : BitVec 8) : zf_spec r.toNat = bool_to_bits (r == 0) := by
  have := zf_spec8_eq r
  simpa [BitVec.toNatInt] using this

omit [SailChoice] in
theorem extractLsb_77 (r : BitVec 8) : Sail.BitVec.extractLsb r 7 7 = bool_to_bits r.msb :=
  sf_spec8_eq r

omit [SailChoice] in
theorem logbit_7 (r : BitVec 8) : logbit_bits 7 r = bool_to_bits r.msb := by
  rw [← sf_spec8_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  simp [logbit_bits, sf_spec8, Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.access,
    BitVec.join1]
  have : r[7]! = r[7] := by simp
  rw [this]; cases r[7] <;> rfl

theorem bitslice8_run (a : BitVec 8) (low : Int) (h0 : 0 ≤ low) (h : low + 1 ≤ 8)
    (σ : XState) :
    (bitslice a low 1).run σ = .ok (bool_to_bits (a.getLsbD low.toNat)) σ := by
  have h2 : low + 1 ≤ ((8 : Nat) : Int) := by omega
  simp only [bitslice, Sail.BitVec.length, run_bind]
  simp only [ge_iff_le, h0, decide_true, Bool.and_true,
    show (0 : Int) < 1 by decide, h2,
    ↓reduceIte, run_pure]
  rw [show low + 1 - 1 = low by omega]
  have hA : ∀ (p : Bool) (m : String), p = true → (assert p m : SailM Unit).run σ = .ok () σ := by
    intro p m hp; subst hp; rfl
  rw [hA _ _ (by simp)]
  dsimp only
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  cases hb : a.getLsbD low.toNat <;> simp_all [Sail.BitVec.extractLsb, bool_to_bits]

/-! ## `shl` at 8 bits, by count -/

theorem shl8_spec_zero (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpec 4 1 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_8, trunc_setWidth8, shl_res8,
    show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.shiftLeft_zero]
  rfl

theorem shl8_spec_one (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpec 4 1 (x.setWidth 64) 1#6 f).run σ = .ok ((x <<< 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags8 f x.msb (x <<< 1)) (bool_to_bits (x.msb != (x <<< 1).msb)),
      afMask) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_8, trunc_setWidth8, shl_res8,
    show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, b_xor_run, run_pure, extractLsb_77, logbit_7, bits_xor,
    pf_spec8_run, zf_spec8_eq, sf_spec8_eq]
  rfl

theorem shl8_spec_mid (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc8 : c.toNat < 8)
    (f : BitVec 32) (σ : XState) :
    (shiftSpec 4 1 (x.setWidth 64) c f).run σ = .ok ((x <<< c.toNat).setWidth 64,
      shiftFlags8 f (x.getLsbD (8 - c.toNat)) (x <<< c.toNat), afOfMask) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_8, trunc_setWidth8, shl_res8]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h8 : ¬ ((8 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind,
    bitslice8_run x (8 - (c.toNat : Int)) (by omega) (by omega),
    show (8 - (c.toNat : Int)).toNat = 8 - c.toNat by omega,
    pf_spec8_run, Int.toNat_natCast, zf_spec8_toNat, sf_spec8_eq, run_pure]
  rfl

theorem shl8_spec_big (x : BitVec 8) (c : BitVec 6) (hc : 8 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpec 4 1 (x.setWidth 64) c f).run σ = .ok ((x <<< c.toNat).setWidth 64,
      pzsFlags8 f (x <<< c.toNat), cfAfOfMask) σ := by
  rw [shiftSpec_shl]
  simp only [sal_shl_spec, sal_shl_spec_8, trunc_setWidth8, shl_res8]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h8 : ((8 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h8, decide_true, ↓reduceIte, run_bind, pf_spec8_run, Int.toNat_natCast,
    zf_spec8_toNat, sf_spec8_eq, run_pure]
  rfl

/-! ## `shr` at 8 bits, by count -/

omit [SailChoice] in
theorem shr_res8 (a : BitVec 8) (c : BitVec 6) :
    bits_of_int (ash_int (BitVec.toNatInt a)
      (BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 9))) 8 = a >>> c.toNat := by
  have hc64 : c.toNat < 64 := c.isLt
  have ht : BitVec.toInt (bits_of_int (-(BitVec.toNatInt c)) 9) = -(c.toNat : Int) := by
    simp only [bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toInt_ofInt]
    simp only [Int.bmod]; split <;> omega
  rw [ht]
  simp only [ash_int, bits_of_int_eq, BitVec.toNatInt, Int.ofNat_eq_natCast]
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : c.toNat = 0
  · simp [h0]
  · have h1 : (-(c.toNat : Int) == 0) = false := by simp; omega
    have h2 : (-(c.toNat : Int) >b 0) = false := by simp
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.neg_neg, Sail.Int.shiftr]
    rw [iterate_div2, show ((2 : Int) ^ c.toNat) = ((2 ^ c.toNat : Nat) : Int) by simp,
      ← Int.natCast_ediv, BitVec.toNat_ofInt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : a.toNat / 2 ^ c.toNat < 2 ^ 8 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt this]

omit [SailChoice] in
theorem extractLsb_00_8 (r : BitVec 8) :
    Sail.BitVec.extractLsb r 0 0 = bool_to_bits (r.getLsbD 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  cases h : r.getLsbD 0 <;> simp_all [Sail.BitVec.extractLsb, bool_to_bits]

theorem shr8_spec_zero (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpec 5 1 (x.setWidth 64) 0#6 f).run σ = .ok (x.setWidth 64, f, 0#32) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_8, trunc_setWidth8, shr_res8, show (0#6).toNat = 0 from rfl]
  simp only [eq_bits_nat, show BitVec.toNatInt 0#6 = ((0 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, BitVec.ushiftRight_zero]
  rfl

theorem shr8_spec_one (x : BitVec 8) (f : BitVec 32) (σ : XState) :
    (shiftSpec 5 1 (x.setWidth 64) 1#6 f).run σ = .ok ((x >>> 1).setWidth 64,
      _update_rflagsbits_of (shiftFlags8 f (x.getLsbD 0) (x >>> 1)) (bool_to_bits x.msb),
      afMask) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_8, trunc_setWidth8, shr_res8, show (1#6).toNat = 1 from rfl]
  simp only [eq_bits_nat_c 1#6 0 (by omega) (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [eq_bits_nat, show BitVec.toNatInt 1#6 = ((1 : Nat) : Int) from rfl, beq_self_eq_true,
    ↓reduceIte, run_bind, run_pure, extractLsb_00_8, extractLsb_77, pf_spec8_run,
    zf_spec8_eq, sf_spec8_eq]
  rfl

theorem shr8_spec_mid (x : BitVec 8) (c : BitVec 6) (hc : 2 ≤ c.toNat) (hc8 : c.toNat < 8)
    (f : BitVec 32) (σ : XState) :
    (shiftSpec 5 1 (x.setWidth 64) c f).run σ = .ok ((x >>> c.toNat).setWidth 64,
      shiftFlags8 f (x.getLsbD (c.toNat - 1)) (x >>> c.toNat), afOfMask) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_8, trunc_setWidth8, shr_res8]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h8 : ¬ ((8 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind,
    bitslice8_run x ((c.toNat : Int) - 1) (by omega) (by omega),
    show ((c.toNat : Int) - 1).toNat = c.toNat - 1 by omega,
    pf_spec8_run, Int.toNat_natCast, zf_spec8_toNat, sf_spec8_eq, run_pure]
  rfl

theorem shr8_spec_big (x : BitVec 8) (c : BitVec 6) (hc : 8 ≤ c.toNat) (f : BitVec 32)
    (σ : XState) :
    (shiftSpec 5 1 (x.setWidth 64) c f).run σ = .ok ((x >>> c.toNat).setWidth 64,
      pzsFlags8 f (x >>> c.toNat), cfAfOfMask) σ := by
  rw [shiftSpec_shr]
  simp only [shr_spec, shr_spec_8, trunc_setWidth8, shr_res8]
  simp only [eq_bits_nat_c c 0 (by omega) (by omega), eq_bits_nat_c c 1 (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte, run_bind, run_pure]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  have h8 : ((8 : Int) ≤ (c.toNat : Int)) := by omega
  simp only [h8, decide_true, ↓reduceIte, run_bind, pf_spec8_run, Int.toNat_natCast,
    zf_spec8_toNat, sf_spec8_eq, run_pure]
  rfl

/-! ## The handler at operand size 1 -/

omit [SailChoice] in
theorem trunc_zext_a8 (a : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 8).setWidth 64) 512) 64 =
      (a.setWidth 8).setWidth 64 := by
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

/-- After `write_user_rflags`, the size-1 register write is the size-8 write of the register
with its low byte replaced. -/
theorem wur_write1_run {σ : XState} (hlog : σ.regs.get? .log_register_writes = some false)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) (out undef : BitVec 32) (i : BitVec 4)
    (v : BitVec 64) (rex : BitVec 8) (hi : rex ≠ 0#8 ∨ i.toNat < 4) {old : BitVec 64}
    (hold : gprGet? σ.regs (regOfIdx i) = some old) (rest : SailM Unit) :
    (do write_user_rflags out undef
        write_rgfi_size (bits_of_int 1 4) i v rex
        rest).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) i (mergeLow8 old (v.setWidth 8)) rex
          rest).run σ := by
  obtain ⟨c, p, a, z, s, o, cs, -, -, -, -, -, -, hw⟩ := write_user_rflags_ex out undef hf
  have hlog' : (σ.regs.insert .rflags (updFlags f c p a z s o)).get? .log_register_writes =
      some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  have hold' : gprGet? (σ.regs.insert .rflags (updFlags f c p a z s o)) (regOfIdx i) =
      some old := by
    rw [gprGet?_insert_of_not_gpr _ _ (fun q => by cases q <;> decide)]; exact hold
  rw [run_bind, hw, run_bind, hw]
  dsimp only
  generalize σ.regs.insert .rflags (updFlags f c p a z s o) = RR at hlog' hold' ⊢
  rw [run_bind, run_bind,
    write_rgfi_size1_run (σ := { σ with regs := RR, choiceState := cs }) _ _ _ hlog' hi hold',
    write_rgfi_size8_run (σ := { σ with regs := RR, choiceState := cs }) _ _ _ hlog']

omit [SailChoice] in
theorem trunc_mask_res8 (res : BitVec 64) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 1) res)) 128)
      64).setWidth 8 = res.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, sail_mask, trunc, Sail.BitVec.length]

/-- `[REX] C0 /k ib` on a low-byte register (mod = 11), after decode, `k` one of shl 4, shr 5. -/
theorem shift8_ib_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ j ≤ L + 1, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm ib : BitVec 8} (pn : BitVec 4) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : k = 4 ∨ k = 5) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    (hb : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat < 4)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpec k 1 ((a.setWidth 8).setWidth 64) ((ib.setWidth 5).setWidth 6)
      f).run σ' = .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xC0#8 pn) rex 0xC0#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow8 a (res.setWidth 8)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48)).run σ := by
  rw [dispatch_C0_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _)
    (by rw [hreg]; rcases hk with rfl | rfl <;> decide)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    select_operand_size, ↓reduceIte, run_pure, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg1_run (Int.toNat 1) rfl _ _ _ _ _ _ _ _ _ hi hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  simp only [Nat.add_zero, eq_bits_nat,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
      pc + BitVec.ofNat 64 L from hcL,
    rme_size1_run h hrip hcL (fun _ => ib) hb 1 (by decide),
    add_to_iptr_off σ pc L 1 hcL (by decide) (hc (L + 1) (by omega)), truncate_signExtend_49,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) (hc (L + 1) (by omega)),
    is_some, Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, Bool.not_true,
    Bool.false_and]
  rw [grp2_sel _ k (by omega) hreg]
  simp only [trunc_zext_a8, rbAcc_one, count_mask31, show Int.toNat 1 = 1 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((1 : Nat) : Int) = 1 from rfl]
  have hw := wur_write1_run h.log_register_writes hf out undef _
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 1) res)) 128) 64)
    rex hi hdst (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 (L + 1)).setWidth 48))
  simp only [run_bind, trunc_mask_res8] at hw
  exact hw

/-- `[REX] D0 /k` on a low-byte register (mod = 11), after decode: count 1. -/
theorem shift8_one_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ j ≤ L, Canonical (pc + BitVec.ofNat 64 j))
    {rex modrm : BitVec 8} (pn : BitVec 4) (hmod : _get_modr_m_mod modrm = 3#2)
    (k : Nat) (hk : k = 4 ∨ k = 5) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 k)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (hi : rex ≠ 0#8 ∨ (reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat < 4)
    (hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    {res : BitVec 64} {out undef : BitVec 32}
    (hspec : ∀ σ', (shiftSpec k 1 ((a.setWidth 8).setWidth 64) 1#6 f).run σ' =
      .ok (res, out, undef) σ') :
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xD0#8 pn) rex 0xD0#8 modrm 0#8).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) (reg_index (_get_modr_m_r_m modrm) rex 0#2)
            (mergeLow8 a (res.setWidth 8)) rex
          write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ := by
  rw [dispatch_D0_raw, grp2_exec _ _ _ _ _ _ _ _ (pfOf_lck _ _)
    (by rw [hreg]; rcases hk with rfl | rfl <;> decide)]
  simp only [x86_sal_sar_shl_shr_rcl_rcr_rol_ror, run_bind, BitVec.reduceBEq, Bool.or_false,
    Bool.false_or, select_operand_size, ↓reduceIte, run_pure,
    select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg1_run (Int.toNat 1) rfl _ _ _ _ _ _ _ _ _ hi hdst,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e1 : Sail.BitVec.truncate (bits_of_int 31 256 &&& 1#256) 6 = 1#6 := by
    have := count_mask31 1#8
    rwa [show Sail.BitVec.zeroExtend (1#8) 256 = 1#256 from rfl] at this
  simp only [Nat.add_zero, eq_bits_nat, truncate_signExtend_49, run_pure,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some,
    Bool.false_eq_true, ↓reduceIte, readReg_run hf, run_bind, Bool.not_true, Bool.false_and]
  rw [grp2_sel _ k (by omega) hreg]
  simp only [trunc_zext_a8, e1, show Int.toNat 1 = 1 from rfl, hspec]
  simp only [x86_operand_to_reg_mem, BitVec.reduceBEq, ↓reduceIte,
    show ((1 : Nat) : Int) = 1 from rfl]
  have hw := wur_write1_run h.log_register_writes hf out undef _
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (sail_mask 64 (trunc (Int.toNat 1) res)) 128) 64)
    rex hi hdst (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48))
  simp only [run_bind, trunc_mask_res8] at hw
  exact hw

end KrakenRefinement.Model.AluImm
