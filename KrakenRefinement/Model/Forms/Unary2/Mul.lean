import KrakenRefinement.Model.Forms.Unary2.Neg
import KrakenRefinement.Model.Forms.AluReg.Imul
import KrakenRefinement.Model.Preserve

/-!
# Stage E2 (`Unary2`), model side: one-operand `mul` and `imul` (`[REX] F7 /4`, `F7 /5`, mod = 11)

`x86_mul` and `x86_imul_op_en_m` (`Out/Multiply.lean:42-186`) read `rax` (at the operand size)
and the source, write the low half of the product to `rax` and the high half to `rdx` (in that
order, `write_rgfi_size`, which zero-extends at operand size 4), then write CF, PF, AF, ZF, SF, OF
one at a time: CF = OF = the overflow bit, PF AF ZF SF from four `undef_flg` draws.

* `mul_spec_8_eq`, `mul_spec_4_eq`, `imul_spec_8_eq'`, `imul_spec_4_eq`: the product halves and
  the overflow bit in closed form (`mulHi64`, `mulHi32`, `imulHi64`, `imulHi32`);
* `mul64_exec_run`, `mul32_exec_run`, `imul1_64_exec_run`, `imul1_32_exec_run`: the handler after
  decode, with the four drawn bits and the final choice state stated existentially.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Unary2

/-! ## The products (pure) -/

/-- The high half of the unsigned 128-bit product. -/
def mulHi64 (x y : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)

/-- The high half of the unsigned 64-bit product of two 32-bit values. -/
def mulHi32 (x y : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (x.toNat * y.toNat / 2 ^ 32)

/-- The high half of the signed 128-bit product. -/
def imulHi64 (x y : BitVec 64) : BitVec 64 :=
  (BitVec.ofInt 128 (x.toInt * y.toInt)).extractLsb' 64 64

/-- The high half of the signed 64-bit product of two 32-bit values. -/
def imulHi32 (x y : BitVec 32) : BitVec 32 :=
  (BitVec.ofInt 64 (x.toInt * y.toInt)).extractLsb' 32 32

theorem mul_spec_8_eq (x y : BitVec 64) :
    mul_spec 8 x y = (mulHi64 x y, x * y, BitVec.ofNat 128 (x.toNat * y.toNat)) := by
  have hx := x.isLt; have hy := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  simp only [mul_spec, mul_spec_64, bits_of_int_eq, Sail.BitVec.extractLsb, BitVec.toNatInt,
    Prod.mk.injEq, mulHi64]
  rw [show Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) from rfl,
    BitVec.ofInt_natCast]
  refine ⟨?_, ?_, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb_toNat, BitVec.toNat_ofNat]
    rw [Nat.shiftRight_eq_div_pow]
    generalize x.toNat * y.toNat = P at hp
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb_toNat, BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.shiftRight_zero]
    generalize x.toNat * y.toNat = P at hp
    omega

theorem mul_spec_4_eq (x y : BitVec 64) :
    mul_spec 4 x y = ((mulHi32 (x.setWidth 32) (y.setWidth 32)).setWidth 64,
      (x.setWidth 32 * y.setWidth 32).setWidth 64,
      (BitVec.ofNat 64 ((x.setWidth 32).toNat * (y.setWidth 32).toNat)).setWidth 128) := by
  have hx := (x.setWidth 32).isLt; have hy := (y.setWidth 32).isLt
  have hp : (x.setWidth 32).toNat * (y.setWidth 32).toNat < 2 ^ 64 := by
    calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  simp only [mul_spec, mul_spec_32, bits_of_int_eq, Sail.BitVec.extractLsb, BitVec.toNatInt,
    Prod.mk.injEq, mulHi32, Sail.BitVec.zeroExtend, Sail.BitVec.truncate]
  simp only [BitVec.truncate_eq_setWidth]
  rw [show Int.ofNat (x.setWidth 32).toNat * Int.ofNat (y.setWidth 32).toNat =
    (((x.setWidth 32).toNat * (y.setWidth 32).toNat : Nat) : Int) from rfl, BitVec.ofInt_natCast]
  refine ⟨?_, ?_, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb_toNat, BitVec.toNat_ofNat]
    rw [Nat.shiftRight_eq_div_pow]
    generalize (x.setWidth 32).toNat * (y.setWidth 32).toNat = P at hp
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb_toNat, BitVec.toNat_ofNat,
      BitVec.toNat_mul, Nat.shiftRight_zero]
    generalize (x.setWidth 32).toNat * (y.setWidth 32).toNat = P at hp
    omega

theorem imul_spec_8_eq' (x y : BitVec 64) : ∃ p, imul_spec 8 x y =
    (imulHi64 x y, x * y, p, bool_to_bits ((x * y).toInt != x.toInt * y.toInt)) := by
  obtain ⟨hi, p, he⟩ := AluReg.imul_spec_8_eq x y
  refine ⟨p, ?_⟩
  rw [he]
  have : hi = imulHi64 x y := by
    have h2 := congrArg (fun t => t.1) he
    simp only [imul_spec, imul_spec_64, Sail.BitVec.extractLsb, bits_of_int_eq] at h2
    rw [← h2, imulHi64]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb_toNat, BitVec.extractLsb'_toNat]
  rw [this]

theorem mul32_toInt_bound (x y : BitVec 32) :
    -(2 ^ 63 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ 63 := by
  have hx1 := BitVec.toInt_lt (x := x); have hx2 := BitVec.le_toInt (x := x)
  have hy1 := BitVec.toInt_lt (x := y); have hy2 := BitVec.le_toInt (x := y)
  have ha : x.toInt.natAbs ≤ 2 ^ 31 := by simp at hx1 hx2; omega
  have hb : y.toInt.natAbs ≤ 2 ^ 31 := by simp at hy1 hy2; omega
  have hab : (x.toInt * y.toInt).natAbs ≤ 2 ^ 62 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)
  omega

theorem imul_spec_4_eq (x y : BitVec 64) : ∃ p, imul_spec 4 x y =
    ((imulHi32 (x.setWidth 32) (y.setWidth 32)).setWidth 64,
      (x.setWidth 32 * y.setWidth 32).setWidth 64, p,
      bool_to_bits ((x.setWidth 32 * y.setWidth 32).toInt !=
        (x.setWidth 32).toInt * (y.setWidth 32).toInt)) := by
  refine ⟨(BitVec.ofInt 64 ((x.setWidth 32).toInt * (y.setWidth 32).toInt)).setWidth 128, ?_⟩
  simp only [imul_spec, imul_spec_32, Sail.BitVec.extractLsb, Sail.BitVec.signExtend,
    bits_of_int_eq, Sail.BitVec.zeroExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth]
  simp only [Prod.mk.injEq, true_and]
  generalize x.setWidth 32 = a
  generalize y.setWidth 32 = b
  obtain ⟨h1, h2⟩ := mul32_toInt_bound a b
  have e : BitVec.extractLsb 31 0 (BitVec.ofInt 64 (a.toInt * b.toInt)) = a * b := by
    have e1 : BitVec.extractLsb 31 0 (BitVec.ofInt 64 (a.toInt * b.toInt)) =
        BitVec.ofInt 32 (a.toInt * b.toInt) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
      omega
    rw [e1]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt, BitVec.toInt_mul]
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rw [e]
  · rw [e]
    congr 1
    rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, ne_eq, ne_eq,
      ← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt,
      Int.bmod_eq_of_le] <;> omega

/-! ## The handlers -/

variable [SailChoice]

theorem grp3_mul (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 4#3) :
    grp3Chain pm sr tr pf rex op modrm sib = x86_mul pm sr tr pf rex op modrm sib := by
  simp [grp3Chain, hreg, hlck]

theorem grp3_imul1 (pm sr tr pf rex op modrm sib) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 5#3) :
    grp3Chain pm sr tr pf rex op modrm sib = x86_imul_op_en_m pm sr tr pf rex op modrm sib := by
  simp [grp3Chain, hreg, hlck]

/-- The model state after `rax := lo`, `rdx := hi`, rflags `updFlags f c p a z s c`, rip. -/
abbrev mulPost (σ : XState) (lo hi : BitVec 64) (f : BitVec 32) (c p a z s : BitVec 1)
    (pc : BitVec 64) (cs : SailChoice.src.α) : XState :=
  { σ with
    regs := ((gprSet (gprSet σ.regs .rax lo) .rdx hi).insert .rflags
      (updFlags f c p a z s c)).insert .rip pc
    choiceState := cs }

/-- The flag tail shared by `x86_mul` (both branches) and `x86_imul_op_en_m`: CF := `c`, four
draws, OF := `c`, then `write_iptr`. -/
theorem mul_flags_tail {σ : XState} (h : UserMode64 σ) {f : BitVec 32} (c : BitVec 1)
    {lo hi : BitVec 64} (hf : σ.regs.get? .rflags = some f) {x : BitVec 64} (hx : Canonical x) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    ((do
      (do
        let rflags_var ← readReg Register.rflags
        writeReg Register.rflags (_update_rflagsbits_cf rflags_var c)
        let rflags_var ← readReg Register.rflags
        let sailval ← undef_flg ()
        writeReg Register.rflags (_update_rflagsbits_pf rflags_var sailval)
        let rflags_var ← readReg Register.rflags
        let sailval ← undef_flg ()
        writeReg Register.rflags (_update_rflagsbits_af rflags_var sailval)
        let rflags_var ← readReg Register.rflags
        let sailval ← undef_flg ()
        writeReg Register.rflags (_update_rflagsbits_zf rflags_var sailval)
        let rflags_var ← readReg Register.rflags
        let sailval ← undef_flg ()
        writeReg Register.rflags (_update_rflagsbits_sf rflags_var sailval)
        let rflags_var ← readReg Register.rflags
        writeReg Register.rflags (_update_rflagsbits_of rflags_var c))
      write_iptr .Mode_64bit (x.setWidth 48)) : SailM Unit).run
        { σ with regs := gprSet (gprSet σ.regs .rax lo) .rdx hi } =
      .ok () (mulPost σ lo hi f c p a z s x cs) := by
  have hlog := h.log_register_writes
  have hf' : (gprSet (gprSet σ.regs .rax lo) .rdx hi).get? .rflags = some f := by
    rw [rflags_gprSet, rflags_gprSet]; exact hf
  simp only [run_bind]
  rw [readReg_run' .rflags]
  simp only [hf']
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hx (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `x86_mul`'s two flag branches: CF = OF = (high half ≠ 0). -/
theorem mul_if_tail {σ : XState} (h : UserMode64 σ) {f : BitVec 32} {lo hi : BitVec 64}
    (hf : σ.regs.get? .rflags = some f) {x : BitVec 64} (hx : Canonical x) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    ((if (hi == 0#64) = true then
      (do
        (do
          let rflags_var ← readReg Register.rflags
          writeReg Register.rflags (_update_rflagsbits_cf rflags_var 0#1)
          let rflags_var ← readReg Register.rflags
          let sailval ← undef_flg ()
          writeReg Register.rflags (_update_rflagsbits_pf rflags_var sailval)
          let rflags_var ← readReg Register.rflags
          let sailval ← undef_flg ()
          writeReg Register.rflags (_update_rflagsbits_af rflags_var sailval)
          let rflags_var ← readReg Register.rflags
          let sailval ← undef_flg ()
          writeReg Register.rflags (_update_rflagsbits_zf rflags_var sailval)
          let rflags_var ← readReg Register.rflags
          let sailval ← undef_flg ()
          writeReg Register.rflags (_update_rflagsbits_sf rflags_var sailval)
          let rflags_var ← readReg Register.rflags
          writeReg Register.rflags (_update_rflagsbits_of rflags_var 0#1))
        write_iptr .Mode_64bit (x.setWidth 48))
      else
      (do
        (do
          let rflags_var ← readReg Register.rflags
          writeReg Register.rflags (_update_rflagsbits_cf rflags_var 1#1)
          let rflags_var ← readReg Register.rflags
          let sailval ← undef_flg ()
          writeReg Register.rflags (_update_rflagsbits_pf rflags_var sailval)
          let rflags_var ← readReg Register.rflags
          let sailval ← undef_flg ()
          writeReg Register.rflags (_update_rflagsbits_af rflags_var sailval)
          let rflags_var ← readReg Register.rflags
          let sailval ← undef_flg ()
          writeReg Register.rflags (_update_rflagsbits_zf rflags_var sailval)
          let rflags_var ← readReg Register.rflags
          let sailval ← undef_flg ()
          writeReg Register.rflags (_update_rflagsbits_sf rflags_var sailval)
          let rflags_var ← readReg Register.rflags
          writeReg Register.rflags (_update_rflagsbits_of rflags_var 1#1))
        write_iptr .Mode_64bit (x.setWidth 48))) : SailM Unit).run
        { σ with regs := gprSet (gprSet σ.regs .rax lo) .rdx hi } =
      .ok () (mulPost σ lo hi f (bool_to_bits (hi != 0)) p a z s x cs) := by
  by_cases hh : hi = 0
  · obtain ⟨p, a, z, s, cs, ht⟩ := mul_flags_tail (lo := lo) (hi := hi) h 0#1 hf hx
    refine ⟨p, a, z, s, cs, ?_⟩
    simp only [hh] at ht ⊢
    exact ht
  · obtain ⟨p, a, z, s, cs, ht⟩ := mul_flags_tail (lo := lo) (hi := hi) h 1#1 hf hx
    refine ⟨p, a, z, s, cs, ?_⟩
    have h1 : (hi == 0#64) = false := by simpa using hh
    have h2 : bool_to_bits (hi != 0) = 1#1 := by simp [bne, h1, bool_to_bits]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
    exact ht

omit [SailChoice] in
theorem regOfIdx_rax : regOfIdx 0x0#4 = .rax := rfl
omit [SailChoice] in
theorem regOfIdx_rdx : regOfIdx 0x2#4 = .rdx := rfl

/-- `mul r64` after decode: `rdx:rax := rax * r` (unsigned), CF = OF = (high half ≠ 0), PF AF ZF
SF drawn. -/
theorem mul64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8} (pn : BitVec 4)
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 4#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x b : BitVec 64}
    (hrax : gprGet? σ.regs .rax = some x)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xF7#8 pn) rex 0xF7#8 modrm 0#8).run σ = .ok ()
      (mulPost σ (x * b) (mulHi64 x b) f (bool_to_bits (mulHi64 x b != 0)) p a z s
        (pc + BitVec.ofNat 64 L) cs) := by
  rw [dispatch_F7_raw, grp3_mul _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_mul, run_bind, show (0xF7#8 == 0xF6#8) = false from rfl,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend b 512) 64 = b := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, rgfi_size8_run,
    regOfIdx_rax, hrax, e3, show Int.toNat 8 = 8 from rfl, mul_spec_8_eq]
  rw [write_rgfi_size8_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size8_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [regOfIdx_rax, regOfIdx_rdx]
  exact mul_if_tail h hf (hc L (by omega))

omit [SailChoice] in
theorem setWidth_32_64_32 (a : BitVec 64) : ((a.setWidth 32).setWidth 64).setWidth 32 =
    a.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp

omit [SailChoice] in
theorem setWidth_64_32_64 (a : BitVec 32) : ((a.setWidth 64).setWidth 32).setWidth 64 =
    a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; simp

/-- `mul r32` after decode: `edx:eax := eax * r32` (unsigned, both zero-extended), CF = OF =
(high half ≠ 0), PF AF ZF SF drawn. -/
theorem mul32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8} (pn : BitVec 4)
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 4#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x b : BitVec 64}
    (hrax : gprGet? σ.regs .rax = some x)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xF7#8 pn) rex 0xF7#8 modrm 0#8).run σ = .ok ()
      (mulPost σ ((x.setWidth 32 * b.setWidth 32).setWidth 64)
        ((mulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64) f
        (bool_to_bits ((mulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64 != 0)) p a z s
        (pc + BitVec.ofNat 64 L) cs) := by
  rw [dispatch_F7_raw, grp3_mul _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  simp only [x86_mul, run_bind, show (0xF7#8 == 0xF6#8) = false from rfl,
    select_operand_size_norexw hw (pfOf_opr _ _), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512) 64 =
      (b.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, rgfi_size4_run,
    regOfIdx_rax, hrax, e3, show Int.toNat 4 = 4 from rfl, mul_spec_4_eq, setWidth_32_64_32]
  rw [write_rgfi_size4_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size4_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [regOfIdx_rax, regOfIdx_rdx, setWidth_64_32_64, setWidth_64_32_64]
  exact mul_if_tail h hf (hc L (by omega))

/-- `imul r64` (one operand) after decode: `rdx:rax := rax * r` (signed), CF = OF = (the product
does not fit in 64 bits), PF AF ZF SF drawn. -/
theorem imul1_64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8}
    (pn : BitVec 4) (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 5#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x b : BitVec 64}
    (hrax : gprGet? σ.regs .rax = some x)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xF7#8 pn) rex 0xF7#8 modrm 0#8).run σ = .ok ()
      (mulPost σ (x * b) (imulHi64 x b) f
        (bool_to_bits ((x * b).toInt != x.toInt * b.toInt)) p a z s
        (pc + BitVec.ofNat 64 L) cs) := by
  rw [dispatch_F7_raw, grp3_imul1 _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  obtain ⟨pr, hpr⟩ := imul_spec_8_eq' x b
  simp only [x86_imul_op_en_m, run_bind, show (0xF7#8 == 0xF6#8) = false from rfl,
    select_operand_size_rexw hw, select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend b 512) 64 = b := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, rgfi_size8_run,
    regOfIdx_rax, hrax, e3, show Int.toNat 8 = 8 from rfl, hpr]
  rw [write_rgfi_size8_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size8_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [regOfIdx_rax, regOfIdx_rdx]
  have hf' : (gprSet (gprSet σ.regs .rax (x * b)) .rdx (imulHi64 x b)).get? .rflags = some f := by
    rw [rflags_gprSet, rflags_gprSet]; exact hf
  rw [readReg_run' .rflags]
  simp only [hf']
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run (hc L (by omega)) (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `imul r32` (one operand) after decode: `edx:eax := eax * r32` (signed, both halves
zero-extended), CF = OF = (the product does not fit in 32 bits), PF AF ZF SF drawn. -/
theorem imul1_32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {rex modrm : BitVec 8}
    (pn : BitVec 4) (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 5#3)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x b : BitVec 64}
    (hrax : gprGet? σ.regs .rax = some x)
    (hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0xF7#8 pn) rex 0xF7#8 modrm 0#8).run σ = .ok ()
      (mulPost σ ((x.setWidth 32 * b.setWidth 32).setWidth 64)
        ((imulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64) f
        (bool_to_bits ((x.setWidth 32 * b.setWidth 32).toInt !=
          (x.setWidth 32).toInt * (b.setWidth 32).toInt)) p a z s
        (pc + BitVec.ofNat 64 L) cs) := by
  rw [dispatch_F7_raw, grp3_imul1 _ _ _ _ _ _ _ _ (pfOf_lck _ _) hreg]
  obtain ⟨pr, hpr⟩ := imul_spec_4_eq ((x.setWidth 32).setWidth 64) ((b.setWidth 32).setWidth 64)
  simp only [setWidth_32_64_32] at hpr
  simp only [x86_imul_op_en_m, run_bind, show (0xF7#8 == 0xF6#8) = false from rfl,
    select_operand_size_norexw hw (pfOf_opr _ _), select_segment_register_pfOf]
  simp +decide only [hmod, operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hsrc,
      BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  have hlog := h.log_register_writes
  have e3 : Sail.BitVec.truncate (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512) 64 =
      (b.setWidth 32).setWidth 64 := by
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, rgfi_size4_run,
    regOfIdx_rax, hrax, e3, show Int.toNat 4 = 4 from rfl, hpr]
  rw [write_rgfi_size4_run _ _ _ hlog]
  dsimp only
  rw [write_rgfi_size4_run _ _ _ (by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog)]
  dsimp only
  rw [regOfIdx_rax, regOfIdx_rdx, setWidth_64_32_64, setWidth_64_32_64]
  have hf' : (gprSet (gprSet σ.regs .rax ((x.setWidth 32 * b.setWidth 32).setWidth 64)) .rdx
      ((imulHi32 (x.setWidth 32) (b.setWidth 32)).setWidth 64)).get? .rflags = some f := by
    rw [rflags_gprSet, rflags_gprSet]; exact hf
  rw [readReg_run' .rflags]
  simp only [hf']
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run (hc L (by omega)) (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide),
      get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.Unary2
