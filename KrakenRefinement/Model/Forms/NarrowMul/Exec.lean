import KrakenRefinement.Model.Forms.Unary2.Mul
import KrakenRefinement.Model.Forms.Narrow.Exec

/-!
# Stage S6 (`NarrowMul`), model side: one-operand `mul`/`imul` at operand size 1 or 2

`x86_mul` and `x86_imul_op_en_m` (`Out/Multiply.lean`) at mod = 11 after decode, with the operand
size, the two register reads (`al`/`ax` and the `r/m` register), the product spec and the register
writes as hypotheses:
* size 1 (`F6 /4`, `F6 /5`): one write, `ax` := the 16-bit product (`write_rgfi_size 2 0`);
* size 2 (`66 F7 /4`, `66 F7 /5`): `ax` := the low half, then `dx` := the high half.
Then CF := OF := the overflow bit (`mul`: high half ≠ 0; `imul`: the spec's `cf_and_of`), PF AF
ZF SF drawn (`undef_flg`), `rip`. `nmulPost` is the final state over the state `σ1` after the
register writes. The closed forms of `mul_spec 1|2` and `imul_spec 1|2` are `mul_spec_1_eq` ….
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.Narrow KrakenRefinement.Model.Unary2

namespace KrakenRefinement.Model.NarrowMul

/-! ## The products (pure) -/

theorem mul_spec_1_eq (x y : BitVec 8) :
    mul_spec 1 (x.setWidth 64) (y.setWidth 64) =
      ((BitVec.ofNat 8 (x.toNat * y.toNat / 2 ^ 8)).setWidth 64, (x * y).setWidth 64,
        (BitVec.ofNat 16 (x.toNat * y.toNat)).setWidth 128) := by
  have hx := x.isLt; have hy := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 16 := by
    calc x.toNat * y.toNat < 2 ^ 8 * 2 ^ 8 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 16 := by rw [← Nat.pow_add]
  simp only [mul_spec, mul_spec_8, bits_of_int_eq, Sail.BitVec.extractLsb, BitVec.toNatInt,
    Prod.mk.injEq, Sail.BitVec.zeroExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth]
  have e : (BitVec.setWidth 8 (BitVec.setWidth 64 x)) = x := by
    apply BitVec.eq_of_toNat_eq; simp
  have e' : (BitVec.setWidth 8 (BitVec.setWidth 64 y)) = y := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e', show Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) from
    rfl, BitVec.ofInt_natCast]
  refine ⟨?_, ?_, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb_toNat, BitVec.toNat_ofNat]
    rw [Nat.shiftRight_eq_div_pow]
    generalize x.toNat * y.toNat = P at hp
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb_toNat, BitVec.toNat_ofNat,
      BitVec.toNat_mul, Nat.shiftRight_zero]
    generalize x.toNat * y.toNat = P at hp
    omega

theorem mul_spec_2_eq (x y : BitVec 16) :
    mul_spec 2 (x.setWidth 64) (y.setWidth 64) =
      ((BitVec.ofNat 16 (x.toNat * y.toNat / 2 ^ 16)).setWidth 64, (x * y).setWidth 64,
        (BitVec.ofNat 32 (x.toNat * y.toNat)).setWidth 128) := by
  have hx := x.isLt; have hy := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 32 := by
    calc x.toNat * y.toNat < 2 ^ 16 * 2 ^ 16 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 32 := by rw [← Nat.pow_add]
  simp only [mul_spec, mul_spec_16, bits_of_int_eq, Sail.BitVec.extractLsb, BitVec.toNatInt,
    Prod.mk.injEq, Sail.BitVec.zeroExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth]
  have e : (BitVec.setWidth 16 (BitVec.setWidth 64 x)) = x := by
    apply BitVec.eq_of_toNat_eq; simp
  have e' : (BitVec.setWidth 16 (BitVec.setWidth 64 y)) = y := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e', show Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) from
    rfl, BitVec.ofInt_natCast]
  refine ⟨?_, ?_, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb_toNat, BitVec.toNat_ofNat]
    rw [Nat.shiftRight_eq_div_pow]
    generalize x.toNat * y.toNat = P at hp
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb_toNat, BitVec.toNat_ofNat,
      BitVec.toNat_mul, Nat.shiftRight_zero]
    generalize x.toNat * y.toNat = P at hp
    omega

/-- The high half of the signed 32-bit product of two 16-bit values. -/
def imulHi16 (x y : BitVec 16) : BitVec 16 :=
  (BitVec.ofInt 32 (x.toInt * y.toInt)).extractLsb' 16 16

theorem mul8_toInt_bound (x y : BitVec 8) :
    -(2 ^ 15 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ 15 := by
  have hx1 := BitVec.toInt_lt (x := x); have hx2 := BitVec.le_toInt (x := x)
  have hy1 := BitVec.toInt_lt (x := y); have hy2 := BitVec.le_toInt (x := y)
  have ha : x.toInt.natAbs ≤ 2 ^ 7 := by simp at hx1 hx2; omega
  have hb : y.toInt.natAbs ≤ 2 ^ 7 := by simp at hy1 hy2; omega
  have hab : (x.toInt * y.toInt).natAbs ≤ 2 ^ 14 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)
  omega

theorem mul16_toInt_bound (x y : BitVec 16) :
    -(2 ^ 31 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ 31 := by
  have hx1 := BitVec.toInt_lt (x := x); have hx2 := BitVec.le_toInt (x := x)
  have hy1 := BitVec.toInt_lt (x := y); have hy2 := BitVec.le_toInt (x := y)
  have ha : x.toInt.natAbs ≤ 2 ^ 15 := by simp at hx1 hx2; omega
  have hb : y.toInt.natAbs ≤ 2 ^ 15 := by simp at hy1 hy2; omega
  have hab : (x.toInt * y.toInt).natAbs ≤ 2 ^ 30 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)
  omega

theorem ovf8_eq (z : BitVec 8) (P : Int) (h1 : -(2 ^ 15 : Int) ≤ P) (h2 : P < 2 ^ 15) :
    (!(z.signExtend 16 == BitVec.ofInt 16 P)) = (z.toInt != P) := by
  have hz1 := BitVec.toInt_lt (x := z); have hz2 := BitVec.le_toInt (x := z)
  simp only [bne]; congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toInt_inj,
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]

theorem ovf16_eq (z : BitVec 16) (P : Int) (h1 : -(2 ^ 31 : Int) ≤ P) (h2 : P < 2 ^ 31) :
    (!(z.signExtend 32 == BitVec.ofInt 32 P)) = (z.toInt != P) := by
  have hz1 := BitVec.toInt_lt (x := z); have hz2 := BitVec.le_toInt (x := z)
  simp only [bne]; congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toInt_inj,
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]

theorem imul_spec_1_eq (x y : BitVec 8) : ∃ hi, imul_spec 1 (x.setWidth 64) (y.setWidth 64) =
    (hi, (x * y).setWidth 64, (BitVec.ofInt 16 (x.toInt * y.toInt)).setWidth 128,
      bool_to_bits ((x * y).toInt != x.toInt * y.toInt)) := by
  have e : (BitVec.setWidth 8 (BitVec.setWidth 64 x)) = x := by
    apply BitVec.eq_of_toNat_eq; simp
  have e' : (BitVec.setWidth 8 (BitVec.setWidth 64 y)) = y := by
    apply BitVec.eq_of_toNat_eq; simp
  refine ⟨(BitVec.extractLsb 15 8 (BitVec.ofInt 16 (x.toInt * y.toInt))).setWidth 64, ?_⟩
  simp only [imul_spec, imul_spec_8, Sail.BitVec.extractLsb, Sail.BitVec.signExtend,
    bits_of_int_eq, Sail.BitVec.zeroExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth, e,
    e']
  simp only [Prod.mk.injEq, true_and]
  obtain ⟨h1, h2⟩ := mul8_toInt_bound x y
  have e2 : BitVec.extractLsb 7 0 (BitVec.ofInt 16 (x.toInt * y.toInt)) = x * y := by
    have e1 : BitVec.extractLsb 7 0 (BitVec.ofInt 16 (x.toInt * y.toInt)) =
        BitVec.ofInt 8 (x.toInt * y.toInt) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
      omega
    rw [e1]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt, BitVec.toInt_mul]
  simp only [e2, true_and]
  rw [ovf8_eq _ _ h1 h2]

theorem imul_spec_2_eq (x y : BitVec 16) : ∃ p, imul_spec 2 (x.setWidth 64) (y.setWidth 64) =
    ((imulHi16 x y).setWidth 64, (x * y).setWidth 64, p,
      bool_to_bits ((x * y).toInt != x.toInt * y.toInt)) := by
  have e : (BitVec.setWidth 16 (BitVec.setWidth 64 x)) = x := by
    apply BitVec.eq_of_toNat_eq; simp
  have e' : (BitVec.setWidth 16 (BitVec.setWidth 64 y)) = y := by
    apply BitVec.eq_of_toNat_eq; simp
  refine ⟨(BitVec.ofInt 32 (x.toInt * y.toInt)).setWidth 128, ?_⟩
  simp only [imul_spec, imul_spec_16, Sail.BitVec.extractLsb, Sail.BitVec.signExtend,
    bits_of_int_eq, Sail.BitVec.zeroExtend, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth, e,
    e']
  simp only [Prod.mk.injEq, true_and]
  obtain ⟨h1, h2⟩ := mul16_toInt_bound x y
  have e2 : BitVec.extractLsb 15 0 (BitVec.ofInt 32 (x.toInt * y.toInt)) = x * y := by
    have e1 : BitVec.extractLsb 15 0 (BitVec.ofInt 32 (x.toInt * y.toInt)) =
        BitVec.ofInt 16 (x.toInt * y.toInt) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
      omega
    rw [e1]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt, BitVec.toInt_mul]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [imulHi16, BitVec.extractLsb_toNat, BitVec.extractLsb'_toNat]
  · rw [e2]
  · simp only [e2]
    rw [ovf16_eq _ _ h1 h2]

/-! ## The flag tail over any register file -/

variable [SailChoice]

/-- The model state after the register writes `R`, rflags `updFlags f c p a z s c`, `rip`. -/
abbrev nmulPost (σ : XState) (R : Std.ExtDHashMap Register RegisterType) (f : BitVec 32)
    (c p a z s : BitVec 1) (pc : BitVec 64) (cs : SailChoice.src.α) : XState :=
  { σ with regs := (R.insert .rflags (updFlags f c p a z s c)).insert .rip pc, choiceState := cs }

/-- CF := `c`, four draws, OF := `c`, then `write_iptr`, from a state with register file `R`. -/
theorem nflags_tail {σ : XState} {R : Std.ExtDHashMap Register RegisterType} {f : BitVec 32}
    (hf : R.get? .rflags = some f) (hlog : R.get? .log_register_writes = some false)
    (c : BitVec 1) {x : BitVec 64} (hx : Canonical x) :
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
      write_iptr .Mode_64bit (x.setWidth 48)) : SailM Unit).run { σ with regs := R } =
      .ok () (nmulPost σ R f c p a z s x cs) := by
  simp only [run_bind]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hx (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `x86_mul`'s two flag branches from register file `R`: CF = OF = (high half ≠ 0). -/
theorem nmul_if_tail {σ : XState} {R : Std.ExtDHashMap Register RegisterType} {f : BitVec 32}
    (hf : R.get? .rflags = some f) (hlog : R.get? .log_register_writes = some false)
    (hi : BitVec 64) {x : BitVec 64} (hx : Canonical x) :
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
        write_iptr .Mode_64bit (x.setWidth 48))) : SailM Unit).run { σ with regs := R } =
      .ok () (nmulPost σ R f (bool_to_bits (hi != 0)) p a z s x cs) := by
  by_cases hh : hi = 0
  · obtain ⟨p, a, z, s, cs, ht⟩ := nflags_tail (σ := σ) hf hlog 0#1 hx
    refine ⟨p, a, z, s, cs, ?_⟩
    simp only [hh] at ht ⊢
    exact ht
  · obtain ⟨p, a, z, s, cs, ht⟩ := nflags_tail (σ := σ) hf hlog 1#1 hx
    refine ⟨p, a, z, s, cs, ?_⟩
    have h1 : (hi == 0#64) = false := by simpa using hh
    have h2 : bool_to_bits (hi != 0) = 1#1 := by simp [bne, h1, bool_to_bits]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
    exact ht

omit [SailChoice] in
theorem setWidth_trunc {n : Nat} (v : BitVec n) (hn : n ≤ 64) :
    Sail.BitVec.truncate (v.setWidth 128) 64 = v.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
  simp [Sail.BitVec.truncate]

omit [SailChoice] in
theorem trunc_zext512 (a : BitVec 64) : Sail.BitVec.truncate (Sail.BitVec.zeroExtend a 512) 64 = a := by
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

/-- `mul r/m8` (`F6 /4`) at mod = 11 after decode: `ax := al * r8`, then the flag tail. -/
theorem nmul8_exec_run {σ : XState} {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0xF6#8)
      rex false pf false false false).run σ' = .ok ((1 : Nat) : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_mul .Mode_64bit sr tr pf rex op modrm 0#8)
    {x y : BitVec 8}
    (hax : (rgfi_size (bits_of_int ((1 : Nat) : Int) 4) 0x0#4 rex).run σ = .ok (x.setWidth 64) σ)
    (hsrc : (rgfi_size (bits_of_int ((1 : Nat) : Int) 4)
      (reg_index (_get_modr_m_r_m modrm) rex 0#2) rex).run σ = .ok (y.setWidth 64) σ)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size 0x2#4 0x0#4 ((BitVec.ofNat 16 (x.toNat * y.toNat)).setWidth 64)
      rex).run σ = .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((BitVec.ofNat 8 (x.toNat * y.toNat / 2 ^ 8)).setWidth 64 != 0))
        p a z s (pc + BitVec.ofNat 64 L) cs) := by
  rw [hdisp]
  simp only [run_bind, x86_mul, hsz, select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hsrc,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hax, trunc_zext512,
    mul_spec_1_eq, setWidth_trunc _ (show 16 ≤ 64 by decide)]
  rw [show ((1 : Nat) : Int) = 1 from rfl]
  simp only [run_bind, hwr]
  exact nmul_if_tail hf hlog _ (hc L (by omega))

/-- `imul r/m8` (`F6 /5`) at mod = 11 after decode: `ax := al * r8` (signed), then CF = OF = (the
product does not fit in 8 bits), PF AF ZF SF drawn. -/
theorem nimul8_exec_run {σ : XState} {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0xF6#8)
      rex false pf false false false).run σ' = .ok ((1 : Nat) : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_imul_op_en_m .Mode_64bit sr tr pf rex op modrm 0#8)
    {x y : BitVec 8}
    (hax : (rgfi_size (bits_of_int ((1 : Nat) : Int) 4) 0x0#4 rex).run σ = .ok (x.setWidth 64) σ)
    (hsrc : (rgfi_size (bits_of_int ((1 : Nat) : Int) 4)
      (reg_index (_get_modr_m_r_m modrm) rex 0#2) rex).run σ = .ok (y.setWidth 64) σ)
    {R : Std.ExtDHashMap Register RegisterType}
    (hwr : (write_rgfi_size 0x2#4 0x0#4 ((BitVec.ofInt 16 (x.toInt * y.toInt)).setWidth 64)
      rex).run σ = .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((x * y).toInt != x.toInt * y.toInt))
        p a z s (pc + BitVec.ofNat 64 L) cs) := by
  obtain ⟨hi, hpr⟩ := imul_spec_1_eq x y
  rw [hdisp]
  simp only [run_bind, x86_imul_op_en_m, hsz, select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hsrc,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hax, trunc_zext512,
    hpr, setWidth_trunc _ (show 16 ≤ 64 by decide)]
  rw [show ((1 : Nat) : Int) = 1 from rfl]
  simp only [run_bind, hwr]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run (hc L (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `mul r/m16` (`66 F7 /4`) at mod = 11 after decode: `ax := lo`, `dx := hi` of `ax * r16`, then
the flag tail. -/
theorem nmul16_exec_run {σ : XState} {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0xF6#8)
      rex false pf false false false).run σ' = .ok ((2 : Nat) : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_mul .Mode_64bit sr tr pf rex op modrm 0#8)
    {x y : BitVec 16}
    (hax : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x0#4 rex).run σ = .ok (x.setWidth 64) σ)
    (hsrc : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_r_m modrm) rex 0#2) rex).run σ = .ok (y.setWidth 64) σ)
    {R1 R : Std.ExtDHashMap Register RegisterType}
    (hwr1 : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x0#4 ((x * y).setWidth 64)
      rex).run σ = .ok () { σ with regs := R1 })
    (hwr2 : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x2#4
      ((BitVec.ofNat 16 (x.toNat * y.toNat / 2 ^ 16)).setWidth 64) rex).run { σ with regs := R1 } =
        .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ = .ok ()
      (nmulPost σ R f
        (bool_to_bits ((BitVec.ofNat 16 (x.toNat * y.toNat / 2 ^ 16)).setWidth 64 != 0))
        p a z s (pc + BitVec.ofNat 64 L) cs) := by
  rw [hdisp]
  simp only [run_bind, x86_mul, hsz, select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hsrc,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hax, trunc_zext512,
    mul_spec_2_eq]
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hwr1 hwr2 ⊢
  simp only [hwr1, hwr2]
  exact nmul_if_tail hf hlog _ (hc L (by omega))

/-- `imul r/m16` (`66 F7 /5`) at mod = 11 after decode: `ax := lo`, `dx := hi` of the signed
product, then CF = OF = (the product does not fit in 16 bits), PF AF ZF SF drawn. -/
theorem nimul16_exec_run {σ : XState} {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} {rex op modrm : BitVec 8} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0)
    (hsz : ∀ σ', (select_operand_size .Mode_64bit (op == 0xF6#8)
      rex false pf false false false).run σ' = .ok ((2 : Nat) : Int) σ')
    (hmod : _get_modr_m_mod modrm = 3#2)
    (hdisp : ∀ sr tr, one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm 0#8 =
      x86_imul_op_en_m .Mode_64bit sr tr pf rex op modrm 0#8)
    {x y : BitVec 16}
    (hax : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x0#4 rex).run σ = .ok (x.setWidth 64) σ)
    (hsrc : (rgfi_size (bits_of_int ((2 : Nat) : Int) 4)
      (reg_index (_get_modr_m_r_m modrm) rex 0#2) rex).run σ = .ok (y.setWidth 64) σ)
    {R1 R : Std.ExtDHashMap Register RegisterType}
    (hwr1 : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x0#4 ((x * y).setWidth 64)
      rex).run σ = .ok () { σ with regs := R1 })
    (hwr2 : (write_rgfi_size (bits_of_int ((2 : Nat) : Int) 4) 0x2#4
      ((imulHi16 x y).setWidth 64) rex).run { σ with regs := R1 } = .ok () { σ with regs := R })
    {f : BitVec 32} (hf : R.get? .rflags = some f)
    (hlog : R.get? .log_register_writes = some false) :
    ∃ (p a z s : BitVec 1) (cs : SailChoice.src.α),
    (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex op modrm 0#8).run σ = .ok ()
      (nmulPost σ R f (bool_to_bits ((x * y).toInt != x.toInt * y.toInt))
        p a z s (pc + BitVec.ofNat 64 L) cs) := by
  obtain ⟨pr, hpr⟩ := imul_spec_2_eq x y
  rw [hdisp]
  simp only [run_bind, x86_imul_op_en_m, hsz, select_segment_register_pf hseg hadr, hmod]
  simp +decide only [Int.toNat_natCast, operand_rm_reg_run _ _ _ _ _ _ _ _ _ _ hsrc,
    BitVec.reduceBEq]
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  rw [e2, add_to_iptr_off σ pc L 0 (hc L (by omega)) (by decide) (hc L (by omega))]
  simp only [Nat.add_zero, check_instruction_length_ok L hL (canonical_of_offsets hc)
    (hc L (by omega)), is_some, Bool.false_eq_true, ↓reduceIte, run_bind, hax, trunc_zext512,
    hpr]
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hwr1 hwr2 ⊢
  simp only [hwr1, hwr2]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run (hc L (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.NarrowMul
