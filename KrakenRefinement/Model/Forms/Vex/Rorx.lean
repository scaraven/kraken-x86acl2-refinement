import KrakenRefinement.Model.Forms.Vex.Shx
import KrakenRefinement.Model.Lib.Rotate

/-!
# Stage S1: `rorx` with a register source, model side

`VEX.LZ.F2.0F3A.W1 F0 /r ib` (64 bits) and `.W0` (32 bits), mod = 11: `x86_rorx`
(`Out/RotateAndShift.lean:343-378`) reads the source from ModRM.rm at the operand size and the
immediate byte after ModRM, rotates right by the byte masked to 6 (64 bits) or 5 (32 bits) bits
(`rorx_spec`), writes ModRM.reg (`write_rgfi_size`, which zero-extends at operand size 4) and
writes no flag.

* `vex3_decode_run3`: `vex3_decode_run` for map `0F3A` (`m-mmmm` = 3);
* `dispatch_rorx`: `vex_0f3a_execute` on `F0` with VEX.vvvv = 1111b, L = 0 and pp = 3, either W;
* `rorx64_run`, `rorx32_run`: the handler.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Unary2
open KrakenRefinement.Model.Shift2 KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

/-- `vex3_decode_run` for map `0F3A`: the three-byte prefix `C4 b1 b2` (`b2` at `pc + T`), the
opcode at `pc + T + 1` and ModRM at `pc + T + 2` (no SIB), to `vex_0f3a_execute`. -/
theorem vex3_decode_run3 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 3, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (hrep : _get_prefixes_rep pf = 0)
    (hopr : _get_prefixes_opr pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {b1 b2 op modrm : BitVec 8} (hm : _get_vex3_byte1_m_mmmm b1 = 3#5)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some b2)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some op)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 2))]? = some modrm)
    (hmp : vex_opcode_modr_m_p (vp3 b1 b2) op = true)
    (hns : x86_decode_sib_p modrm false = false) (sr : BitVec 48) :
    (vex_decode_and_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 T).setWidth 48) pf 0#8
        (vpPre 0xC4#8 b1)).run σ =
      (vex_0f3a_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 3)).setWidth 48) pf 0#8
        (vp3 b1 b2) op modrm 0#8).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  have hcT3 : Canonical (pc + BitVec.ofNat 64 (T + 3)) := hc (T + 3) (by omega)
  have hmp' : vex_opcode_modr_m_p (_update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2) op = true :=
    hmp
  simp only [vex_decode_and_execute, run_bind, hlck, hrep, hopr, vpPre_byte0, vpPre_byte1,
    BitVec.reduceBEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_pure,
    Bool.true_and, Mk_vex3_byte1, hm, Bool.or_true, Bool.not_true,
    rme08_fetch_run h hrip _ hb1, add_to_iptr_off σ pc T 1 hcT (by decide) hcT1,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2, hmp',
    rme08_fetch_run h hrip _ hb3, add_to_iptr_off σ pc (T + 2) 1 hcT2 (by decide) hcT3,
    select_address_size, hadr, in_64bit_mode, Int.reduceBEq, Mk_modr_m, Mk_sib,
    hns, show T + 1 + 1 = T + 2 by omega, show T + 2 + 1 = T + 3 by omega]
  rw [show _update_vex_prefixes_byte2 (vpPre 0xC4#8 b1) b2 = vp3 b1 b2 from rfl]
  simp only [vex_prefixes_map_p, vp3_byte0, vp3_byte1, Mk_vex3_byte1, hm]
  rfl

/-- `vex_0f3a_execute` on `F0` with VEX.vvvv = 1111b, L = 0 and pp = 3: the TYPE-13 check, then
`x86_rorx`. -/
theorem dispatch_rorx (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    (hv : d.vvvv = 0xF#4) (hl : d.l = 0#1) (hpp : d.pp = 3#2) :
    vex_0f3a_execute pm sr tr pf rex vp 0xF0#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-13" [":BMI2"] pm pf rex 0xF0#8 modrm sib
          x86_rorx pm sr tr pf rex vp 0xF0#8 modrm sib) := by
  rcases l_cases d.w with hw | hw <;>
  simp +decide only [vex_0f3a_execute, ext_vex_0f3a_execute, Bool.false_eq_true, ↓reduceIte,
    hd.pp, hd.l, hd.w, hd.vvvv, hv, hpp, hl, hw, pure_bind]


omit [SailChoice] in
theorem toNatInt_and3f (ib : BitVec 8) :
    BitVec.toNatInt (ib &&& 0x3F#8) = ((ib.toNat % 64 : Nat) : Int) := by
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toNat_and]
  congr 1
  rw [show (0x3F#8).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

omit [SailChoice] in
theorem toNatInt_and1f (ib : BitVec 8) :
    BitVec.toNatInt (ib &&& 0x1F#8) = ((ib.toNat % 32 : Nat) : Int) := by
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.toNat_and]
  congr 1
  rw [show (0x1F#8).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

omit [SailChoice] in
/-- The model's `rorx` at 64 bits is `rotateRight` by the byte mod 64. -/
theorem rorx_spec_8 (a : BitVec 64) (ib : BitVec 8) :
    rorx_spec 8 a ib = a.rotateRight (ib.toNat % 64) := by
  simp only [rorx_spec, toNatInt_and3f]
  exact rotate_right_bits_eqN a _ (Nat.mod_lt _ (by decide))

omit [SailChoice] in
/-- The model's `rorx` at 32 bits, on the zero-extended source, is in its low 32 bits
`rotateRight` by the byte mod 32. -/
theorem rorx_spec_4 (a : BitVec 32) (ib : BitVec 8) :
    (rorx_spec 4 (a.setWidth 64) ib).setWidth 32 = a.rotateRight (ib.toNat % 32) := by
  simp only [rorx_spec, toNatInt_and1f, rotate_right_bits]
  have hn : ib.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize ib.toNat % 32 = n at hn ⊢
  rw [show Functions.mod (n : Int) 32 = (n : Int) by
    rw [show (32 : Int) = ((32 : Nat) : Int) from rfl, mod_natCast_rot, Nat.mod_eq_of_lt hn]]
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hn]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight]
  rw [show ((32 : Int) - (n : Int)) = Int.ofNat (32 - n) by rw [Int.ofNat_eq_natCast]; omega]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [hi]
  · rw [show -((n : Int)) = Int.negSucc (n - 1) by rw [Int.negSucc_eq]; omega]
    simp only [show n - 1 + 1 = n by omega, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi,
      decide_true, Bool.true_and]
    change ((a.setWidth 64 <<< (32 - n)).getLsbD i || (a.setWidth 64 >>> n).getLsbD i) =
      ((a >>> n).getLsbD i || (a <<< (32 - n)).getLsbD i)
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    by_cases h1 : i < 32 - n <;> by_cases h2 : n + i < 32 <;>
      simp [h1, h2, hi, Bool.or_comm, show i < 64 by omega, show n + i < 64 by omega,
        show i - (32 - n) < 64 by omega]
    all_goals done


/-- The handler at mod = 11, 64 bits (VEX.W = 1), the immediate byte `ib` at `pc + L`:
`reg := rm.rotateRight (ib mod 64)`. -/
theorem rorx64_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 1#1)
    {rex modrm sib ib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib) {a : BitVec 64}
    (hsrc : gprGet? σ.regs
      (regOfIdx (reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2)) = some a) :
    (x86_rorx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf
        rex vp 0xF0#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (a.rotateRight (ib.toNat % 64))).insert .rip (pc + BitVec.ofNat 64 (L + 1)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [x86_rorx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode,
    hd.w, hw, rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq, hmod]
  simp +decide only [↓reduceIte, run_pure,
    operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  have e1 : bits_of_int (1 : Int) 48 = BitVec.ofNat 48 1 := rfl
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, rme08_fetch_run h hrip _ hib,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL hc0 hcL1, is_some, Bool.false_eq_true,
    ↓reduceIte, e3, show Int.toNat 8 = 8 from rfl, rorx_spec_8]
  rw [run_bind, write_rgfi_size8_run _ _ _ hlog]
  exact write_iptr_run (σ := { σ with regs := gprSet σ.regs _ _ }) hcL1 (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)


/-- The handler at mod = 11, 32 bits (VEX.W = 0), the immediate byte `ib` at `pc + L`:
`reg := r/m32.rotateRight (ib mod 32)`, zero-extended. -/
theorem rorx32_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hw : d.w = 0#1)
    {rex modrm sib ib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib) {a : BitVec 64}
    (hsrc : gprGet? σ.regs
      (regOfIdx (reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2)) = some a) :
    (x86_rorx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf
        rex vp 0xF0#8 modrm sib).run σ = .ok ()
      { σ with regs := (gprSet σ.regs
          (regOfIdx (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2))
          (BitVec.setWidth 64 ((a.setWidth 32).rotateRight (ib.toNat % 32)))).insert .rip (pc +
            BitVec.ofNat 64 (L + 1)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (Nat.le_refl _)
  have hlog := h.log_register_writes
  simp only [x86_rorx, run_bind, select_segment_register_pf hseg hadr, in_64bit_mode,
    hd.w, hw, rex_byte_from_vex_eq hd, hadr, BitVec.reduceBEq, hmod]
  simp +decide only [↓reduceIte, run_pure,
    operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc]
  have e2 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  rw [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL]
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((a.setWidth 32).setWidth 64) 512) 64 =
      (a.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, rme08_fetch_run h hrip _ hib,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL hc0 hcL1, is_some, Bool.false_eq_true,
    ↓reduceIte, e3, show Int.toNat 4 = 4 from rfl]
  rw [run_bind, write_rgfi_size4_run _ _ _ hlog, rorx_spec_4]
  exact write_iptr_run (σ := { σ with regs := gprSet σ.regs _ _ }) hcL1 (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)

end KrakenRefinement.Model.Vex
