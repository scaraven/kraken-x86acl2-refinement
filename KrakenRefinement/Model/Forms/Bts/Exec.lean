import KrakenRefinement.Model.Forms.Bt.Exec
import KrakenRefinement.Model.Lib.MovImm

/-!
# Stage S3 (`Bts`), model side: `bts` and `btc` on a register base

`x86_bts_0f_ab` (`0F AB /r`), `x86_btc_0f_bb` (`0F BB /r`) and `x86_bt_bts_btr_btc_0f_ba`
(`0F BA /5 ib`, `/7 ib`) on a register base (mod = 11), operand size 8 (REX.W) or 4, under
lean-sail main e4745c82, whose `set_slice_int` replaces the selected bits and keeps the others
(finding I-8 was lean-sail v6's version, which cut the value to the slice width first). CF :=
the selected bit; PF, AF, SF, OF from four `undef_flg` draws; then the base register gets the
value with that bit set (`bts`) or complemented (`btc`). The register-offset handlers also draw
an `undefined_int` (the unused byte address) before the flags.
* `set_slice_int_one_eq`, `bits_changeSlice_bit`: `changeSlice_int x j 1 v` on a natural `x`
  replaces bit `j` of `x` by the low bit of `v`; `bits_changeSlice_set`/`_flip` specialise it;
* `bts_ab_exec_run`, `btc_bb_exec_run`, `bts_ba_exec_run`, `btc_ba_exec_run` (REX.W) and their
  `32` variants: the handlers after the two-byte decode, the drawn bits and the final choice
  state stated existentially. Offsets as for `bt` (`Model/Forms/Bt/Exec.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Bt

namespace KrakenRefinement.Model.Bts

/-! ## `set_slice_int` on one bit -/

theorem set_slice_int_one_eq (n j : Nat) (c : BitVec 1) :
    set_slice_int 1 (n : Int) j c =
      ((2 ^ j * (2 * (n / 2 ^ j / 2) + c.toNat) + n % 2 ^ j : Nat) : Int) := by
  simp only [set_slice_int]
  have e1 : Int.shiftRight (n : Int) j = ((n / 2 ^ j : Nat) : Int) := by
    show (n : Int) >>> j = _
    rw [Int.shiftRight_eq_div_pow]; push_cast; rfl
  have e2 : ∀ x : Int, Int.shiftLeft x j = x * 2 ^ j := fun x => by
    show x <<< j = _; exact Int.shiftLeft_eq x j
  rw [e1, e2, show (c.toNat.shiftLeft j : Nat) = c.toNat * 2 ^ j from Nat.shiftLeft_eq _ _]
  have h1 := Nat.div_add_mod n (2 ^ j)
  have h2 := Nat.div_add_mod (n / 2 ^ j) 2
  rw [show ((2 : Int) ^ j) = ((2 ^ j : Nat) : Int) by push_cast; rfl]
  generalize n % 2 ^ j = r at h1 ⊢
  generalize n / 2 ^ j = m at h1 h2 ⊢
  generalize 2 ^ j = P at h1 h2 ⊢
  have : Int.emod (m : Int) (2 ^ 1) = ((m % 2 : Nat) : Int) := by push_cast; rfl
  rw [this]
  generalize m % 2 = t at h2 ⊢
  generalize m / 2 = q at h2 ⊢
  subst h2 h1
  push_cast
  simp only [Int.mul_add, Int.mul_comm]
  omega


/-- Bit `j` of `x` replaced by `c`, the others kept, at the level of `testBit`. -/
theorem testBit_setBit (n j : Nat) (c : BitVec 1) (i : Nat) :
    (2 ^ j * (2 * (n / 2 ^ j / 2) + c.toNat) + n % 2 ^ j).testBit i =
      if i = j then c.getLsbD 0 else n.testBit i := by
  have hr : n % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  rw [Nat.testBit_two_pow_mul_add _ hr]
  conv => rhs; rw [← Nat.div_add_mod n (2 ^ j), Nat.testBit_two_pow_mul_add _ hr]
  have hc : c.toNat < 2 := c.isLt
  by_cases hij : i < j
  · simp [hij, show i ≠ j by omega]
  · simp only [hij, ite_false]
    obtain ⟨k, rfl⟩ : ∃ k, i = j + k := ⟨i - j, by omega⟩
    rw [show j + k - j = k by omega]
    rcases k with _ | k
    · simp only [Nat.add_zero, ite_true]
      rw [Nat.testBit_zero, BitVec.getLsbD, Nat.testBit_zero]
      simp
    · simp only [show j + (k + 1) ≠ j by omega, ite_false, Nat.testBit_add_one]
      congr 1; omega

/-- The model's `changeSlice_int x j 1 v` on a natural `x` below `2 ^ w` sets bit `j` to the
low bit of `v`. -/
theorem bits_changeSlice_bit {w : Nat} (x : BitVec w) {j : Nat} (hj : j < w) (v : Int) :
    bits_of_int (changeSlice_int (Int.ofNat x.toNat) (j : Int) 1 v) w =
      if (get_slice_int 1 v 0).getLsbD 0 then x ||| (1#w <<< j) else x &&& ~~~(1#w <<< j) := by
  simp only [changeSlice_int, Int.toNat_natCast]
  rw [show Int.toNat 1 = 1 from rfl]
  rw [show Int.ofNat x.toNat = ((x.toNat : Nat) : Int) from rfl, set_slice_int_one_eq,
    bits_of_int_natCast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, testBit_setBit]
  generalize (get_slice_int 1 v 0).getLsbD 0 = c
  by_cases hij : i = j
  · subst hij; cases c <;> simp [hi]
  · cases c <;> simp [hij, hi,
      BitVec.testBit_toNat] <;> omega

/-- `bts`: bit `j` set. -/
theorem bits_changeSlice_set {w : Nat} (x : BitVec w) {j : Nat} (hj : j < w) :
    bits_of_int (changeSlice_int (Int.ofNat x.toNat) (j : Int) 1 1) w = x ||| (1#w <<< j) := by
  rw [bits_changeSlice_bit x hj]; rfl

/-- `btc`: bit `j` complemented (`c` is bit `j` of `x`, as the model reads it). -/
theorem bits_changeSlice_flip {w : Nat} (x : BitVec w) {j : Nat} (hj : j < w) {c : Bool}
    (hc : x.getLsbD j = c) :
    bits_of_int (changeSlice_int (Int.ofNat x.toNat) (j : Int) 1
      (b_not (BitVec.toNatInt (bool_to_bits c)))) w = x ^^^ (1#w <<< j) := by
  subst hc
  rw [bits_changeSlice_bit x hj]
  have hg : ∀ c : Bool, (get_slice_int 1 (b_not (BitVec.toNatInt (bool_to_bits c))) 0).getLsbD 0
      = !c := by decide
  rw [hg]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hij : i = j
  · subst hij; cases hx : x.getLsbD i <;> simp [BitVec.getLsbD_eq_getElem hi] at hx <;>
      simp [hx, hi]
  · have : (1#w <<< j).getLsbD i = false := by
      simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]; omega
    split <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_not, this, hi, decide_true, Bool.or_false, Bool.xor_false, Bool.not_false,
      Bool.and_true]

/-- The 32-bit write of a 64-bit `||| 1 <<< j` on a zero-extended base. -/
theorem set32_or (b : BitVec 64) (j : Nat) :
    ((((b.setWidth 32).setWidth 64 ||| 1#64 <<< j).setWidth 32).setWidth 64) =
      ((b.setWidth 32 ||| 1#32 <<< j).setWidth 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : i < 32 <;> simp [h, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] <;> omega

/-- The same for `^^^`. -/
theorem set32_xor (b : BitVec 64) (j : Nat) :
    ((((b.setWidth 32).setWidth 64 ^^^ 1#64 <<< j).setWidth 32).setWidth 64) =
      ((b.setWidth 32 ^^^ 1#32 <<< j).setWidth 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : i < 32 <;> simp [h, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] <;> omega

theorem truncate_bits_of_int (x : Int) : Sail.BitVec.truncate (bits_of_int x 128) 64 =
    bits_of_int x 64 := by
  simp only [bits_of_int_eq, Sail.BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have h : x % ((2 : Nat) ^ 64 : Nat) = (x % ((2 : Nat) ^ 128 : Nat)) % ((2 : Nat) ^ 64 : Nat) :=
    (Int.emod_emod_of_dvd x ⟨2 ^ 64, by decide⟩).symm
  rw [h]
  have : 0 ≤ x % ((2 : Nat) ^ 128 : Nat) := Int.emod_nonneg _ (by decide)
  generalize x % ((2 : Nat) ^ 128 : Nat) = y at this ⊢
  omega

theorem toNatInt_zext (b : BitVec 64) (k : Nat) (hk : 64 ≤ k) :
    BitVec.toNatInt (Sail.BitVec.zeroExtend b k) = Int.ofNat b.toNat := by
  have := b.isLt
  have : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  simp [BitVec.toNatInt, Sail.BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ k)]

/-! ## The handlers -/

section Run
variable [SailChoice]

theorem undefined_int_run (σ : XState) :
    (undefined_int () : SailM Int).run σ =
      .ok (SailChoice.src.choose Sail.Primitive.int σ.choiceState)
        { σ with choiceState := SailChoice.src.nextState Sail.Primitive.int σ.choiceState } := rfl

/-- The model state after `bts`/`btc` on a register: GPR `d` := `v`, rflags `btFlags`, rip. -/
abbrev btsPost (σ : XState) (d : Reg64) (v : BitVec 64) (f : BitVec 32) (c p a s o : BitVec 1)
    (pc : BitVec 64) (cs : SailChoice.src.α) : XState :=
  { σ with regs := ((gprSet σ.regs d v).insert .rflags (btFlags f c p a s o)).insert .rip pc
           choiceState := cs }

set_option maxRecDepth 4000 in
theorem dispatch_AB (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xAB#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool)
            then x86_fault "(:UD)" else pure ()
          x86_bts_0f_ab pm sr tr pf rex 0xAB#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_BB (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xBB#8 modrm sib =
      (do if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool)
            then x86_fault "(:UD)" else pure ()
          x86_btc_0f_bb pm sr tr pf rex 0xBB#8 modrm sib) := rfl

theorem dispatch_BA5 {pm sr tr pf mp rex modrm sib} (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 5#3) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xBA#8 modrm sib =
      x86_bt_bts_btr_btc_0f_ba pm sr tr pf rex 0xBA#8 modrm sib := by
  rw [dispatch_BA_raw]; simp [baChain, hreg, hlck]

theorem dispatch_BA7 {pm sr tr pf mp rex modrm sib} (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 7#3) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xBA#8 modrm sib =
      x86_bt_bts_btr_btc_0f_ba pm sr tr pf rex 0xBA#8 modrm sib := by
  rw [dispatch_BA_raw]; simp [baChain, hreg, hlck]

/-- `REX.W 0F AB /r` on a register (mod = 11), after the two-byte decode. -/
theorem bts_ab_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b o : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    (hoff : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some o) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bts_0f_ab .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xAB#8 modrm sib).run σ = .ok ()
      (btsPost σ (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
        (b ||| (1#64 <<< (o.toNat % 64)))
        f (bool_to_bits (b.getLsbD (o.toNat % 64))) p a s o' (pc + BitVec.ofNat 64 L) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [x86_bts_0f_ab, run_bind, select_segment_register_pfOf,
    alignment_checking_enabled_p_run h, select_operand_size_rexw hw, rgfi_size8_run, hoff, hmod,
    BitVec.reduceBEq, ↓reduceIte, run_pure, e2]
  have hcL := hc L (Nat.le_refl _)
  have hj : o.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hjX : o.toNat % 64 < 64 := by omega
  have hm : mod (BitVec.toNatInt o) (ash_left_int 8 3) = ((o.toNat % 64 : Nat) : Int) := by
    rw [show ash_left_int 8 3 = ((64 : Nat) : Int) from rfl, BitVec.toNatInt,
      show Int.ofNat o.toNat = ((o.toNat : Nat) : Int) from rfl, mod_natCast _ _ (by decide)]
  have hcf : logbit_bits ((o.toNat % 64 : Nat) : Int) (Sail.BitVec.zeroExtend b 256) =
      bool_to_bits (b.getLsbD (o.toNat % 64)) := logbit_zext b _ hj 256 (by decide)
  have hv : bits_of_int (changeSlice_int (BitVec.toNatInt (Sail.BitVec.zeroExtend b 256))
      ((o.toNat % 64 : Nat) : Int) 1 1) 64 = b ||| (1#64 <<< (o.toNat % 64)) := by
    rw [toNatInt_zext b 256 (by decide)]
    exact bits_changeSlice_set b hjX
  simp only [add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size8_run, hbase, run_pure, hm, hcf, undefined_int_run]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, hv]
  rw [write_rgfi_size8_run _ _ _ (by rw [get?_insert_ne (by decide)]; exact hlog)]
  simp only [gprSet_insert_rflags]
  rw [write_iptr_run hcL (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `REX.W 0F BB /r` on a register (mod = 11), after the two-byte decode. -/
theorem btc_bb_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b o : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    (hoff : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some o) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_btc_0f_bb .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xBB#8 modrm sib).run σ = .ok ()
      (btsPost σ (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
        (b ^^^ (1#64 <<< (o.toNat % 64)))
        f (bool_to_bits (b.getLsbD (o.toNat % 64))) p a s o' (pc + BitVec.ofNat 64 L) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [x86_btc_0f_bb, run_bind, select_segment_register_pfOf,
    alignment_checking_enabled_p_run h, select_operand_size_rexw hw, rgfi_size8_run, hoff, hmod,
    BitVec.reduceBEq, ↓reduceIte, run_pure, e2]
  have hcL := hc L (Nat.le_refl _)
  have hj : o.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hjX : o.toNat % 64 < 64 := by omega
  have hbit : b.getLsbD (o.toNat % 64) = b.getLsbD (o.toNat % 64) := rfl
  have hm : mod (BitVec.toNatInt o) (ash_left_int 8 3) = ((o.toNat % 64 : Nat) : Int) := by
    rw [show ash_left_int 8 3 = ((64 : Nat) : Int) from rfl, BitVec.toNatInt,
      show Int.ofNat o.toNat = ((o.toNat : Nat) : Int) from rfl, mod_natCast _ _ (by decide)]
  have hcf : logbit_bits ((o.toNat % 64 : Nat) : Int) (Sail.BitVec.zeroExtend b 256) =
      bool_to_bits (b.getLsbD (o.toNat % 64)) := logbit_zext b _ hj 256 (by decide)
  have hv : bits_of_int (changeSlice_int (BitVec.toNatInt (Sail.BitVec.zeroExtend b 256))
      ((o.toNat % 64 : Nat) : Int) 1 (b_not (BitVec.toNatInt (bool_to_bits (b.getLsbD (o.toNat % 64)))))) 64 = b ^^^ (1#64 <<< (o.toNat % 64)) := by
    rw [toNatInt_zext b 256 (by decide)]
    exact bits_changeSlice_flip b hjX hbit
  simp only [add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size8_run, hbase, run_pure, hm, hcf, undefined_int_run]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, hv]
  rw [write_rgfi_size8_run _ _ _ (by rw [get?_insert_ne (by decide)]; exact hlog)]
  simp only [gprSet_insert_rflags]
  rw [write_iptr_run hcL (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `0F AB /r` on a register (mod = 11), after the two-byte decode. -/
theorem bts32_ab_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b o : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    (hoff : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some o) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bts_0f_ab .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xAB#8 modrm sib).run σ = .ok ()
      (btsPost σ (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
        ((b.setWidth 32 ||| 1#32 <<< ((o.setWidth 32).toNat % 32)).setWidth 64)
        f (bool_to_bits (b.getLsbD ((o.setWidth 32).toNat % 32))) p a s o' (pc + BitVec.ofNat 64 L) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [x86_bts_0f_ab, run_bind, select_segment_register_pfOf,
    alignment_checking_enabled_p_run h, select_operand_size_norexw hw (pfOf_opr _ _), rgfi_size4_run, hoff, hmod,
    BitVec.reduceBEq, ↓reduceIte, run_pure, e2]
  have hcL := hc L (Nat.le_refl _)
  have hj : (o.setWidth 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hjX : (o.setWidth 32).toNat % 32 < 64 := by omega
  have hm : mod (BitVec.toNatInt ((o.setWidth 32).setWidth 64)) (ash_left_int 4 3) = (((o.setWidth 32).toNat % 32 : Nat) : Int) := by
    rw [show ash_left_int 4 3 = ((32 : Nat) : Int) from rfl, BitVec.toNatInt,
      show Int.ofNat ((o.setWidth 32).setWidth 64).toNat =
        (((o.setWidth 32).toNat : Nat) : Int) by simp; omega, mod_natCast _ _ (by decide)]
  have hcf : logbit_bits (((o.setWidth 32).toNat % 32 : Nat) : Int) (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 256) =
      bool_to_bits (b.getLsbD ((o.setWidth 32).toNat % 32)) := logbit_zext32 b _ hj 256 (by decide)
  have hv : bits_of_int (changeSlice_int (BitVec.toNatInt (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 256))
      (((o.setWidth 32).toNat % 32 : Nat) : Int) 1 1) 64 = ((b.setWidth 32).setWidth 64) ||| (1#64 <<< ((o.setWidth 32).toNat % 32)) := by
    rw [toNatInt_zext ((b.setWidth 32).setWidth 64) 256 (by decide)]
    exact bits_changeSlice_set ((b.setWidth 32).setWidth 64) hjX
  simp only [add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size4_run, hbase, run_pure, hm, hcf, undefined_int_run]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, hv]
  rw [write_rgfi_size4_run _ _ _ (by rw [get?_insert_ne (by decide)]; exact hlog)]
  rw [set32_or b] at *
  simp only [gprSet_insert_rflags]
  rw [write_iptr_run hcL (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `0F BB /r` on a register (mod = 11), after the two-byte decode. -/
theorem btc32_bb_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b o : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    (hoff : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some o) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_btc_0f_bb .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xBB#8 modrm sib).run σ = .ok ()
      (btsPost σ (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
        ((b.setWidth 32 ^^^ 1#32 <<< ((o.setWidth 32).toNat % 32)).setWidth 64)
        f (bool_to_bits (b.getLsbD ((o.setWidth 32).toNat % 32))) p a s o' (pc + BitVec.ofNat 64 L) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [x86_btc_0f_bb, run_bind, select_segment_register_pfOf,
    alignment_checking_enabled_p_run h, select_operand_size_norexw hw (pfOf_opr _ _), rgfi_size4_run, hoff, hmod,
    BitVec.reduceBEq, ↓reduceIte, run_pure, e2]
  have hcL := hc L (Nat.le_refl _)
  have hj : (o.setWidth 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hjX : (o.setWidth 32).toNat % 32 < 64 := by omega
  have hbit : ((b.setWidth 32).setWidth 64).getLsbD ((o.setWidth 32).toNat % 32) = b.getLsbD ((o.setWidth 32).toNat % 32) := by
    simp only [BitVec.getLsbD_setWidth, hj, hjX, decide_true, Bool.true_and]
  have hm : mod (BitVec.toNatInt ((o.setWidth 32).setWidth 64)) (ash_left_int 4 3) = (((o.setWidth 32).toNat % 32 : Nat) : Int) := by
    rw [show ash_left_int 4 3 = ((32 : Nat) : Int) from rfl, BitVec.toNatInt,
      show Int.ofNat ((o.setWidth 32).setWidth 64).toNat =
        (((o.setWidth 32).toNat : Nat) : Int) by simp; omega, mod_natCast _ _ (by decide)]
  have hcf : logbit_bits (((o.setWidth 32).toNat % 32 : Nat) : Int) (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 256) =
      bool_to_bits (b.getLsbD ((o.setWidth 32).toNat % 32)) := logbit_zext32 b _ hj 256 (by decide)
  have hv : bits_of_int (changeSlice_int (BitVec.toNatInt (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 256))
      (((o.setWidth 32).toNat % 32 : Nat) : Int) 1 (b_not (BitVec.toNatInt (bool_to_bits (b.getLsbD ((o.setWidth 32).toNat % 32)))))) 64 = ((b.setWidth 32).setWidth 64) ^^^ (1#64 <<< ((o.setWidth 32).toNat % 32)) := by
    rw [toNatInt_zext ((b.setWidth 32).setWidth 64) 256 (by decide)]
    exact bits_changeSlice_flip ((b.setWidth 32).setWidth 64) hjX hbit
  simp only [add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size4_run, hbase, run_pure, hm, hcf, undefined_int_run]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, hv]
  rw [write_rgfi_size4_run _ _ _ (by rw [get?_insert_ne (by decide)]; exact hlog)]
  rw [set32_xor b] at *
  simp only [gprSet_insert_rflags]
  rw [write_iptr_run hcL (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `REX.W 0F BA /5 ib` on a register (mod = 11), after the two-byte decode (`L` bytes up
to and including the ModRM byte; the imm8 at `pc + L`). -/
theorem bts_ba_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex modrm sib ib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 5#3) (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_bts_btr_btc_0f_ba .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ = .ok ()
      (btsPost σ (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
        (b ||| (1#64 <<< (ib.toNat % 64)))
        f (bool_to_bits (b.getLsbD (ib.toNat % 64))) p a s o' (pc + BitVec.ofNat 64 (L + 1)) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (by omega)
  have hcL1 := hc (L + 1) (Nat.le_refl _)
  simp only [x86_bt_bts_btr_btc_0f_ba, run_bind, select_segment_register_pfOf,
    select_operand_size_rexw hw, hmod, BitVec.reduceBEq]
  simp +decide only [operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hbase]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    rme08_fetch_run h hrip _ hib]
  have hlh : loghead_int (3 + 3) (BitVec.toNatInt ib) = ((ib.toNat % 64 : Nat) : Int) := by
    simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
    simp
  have hj : ib.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hjX : ib.toNat % 64 < 64 := by omega
  have hcf : logbit_bits ((((ib.toNat % 64 : Nat) : Int).toNat : Nat) : Int)
      (Sail.BitVec.zeroExtend b 512) = bool_to_bits (b.getLsbD (ib.toNat % 64)) := by
    rw [Int.toNat_natCast]
    exact logbit_zext b _ hj 512 (by decide)
  have hv : Sail.BitVec.truncate (bits_of_int (changeSlice_int
      (BitVec.toNatInt (Sail.BitVec.zeroExtend b 512))
      (((((ib.toNat % 64 : Nat) : Int).toNat : Nat) : Int)) 1 1) 128) 64 =
      b ||| (1#64 <<< (ib.toNat % 64)) := by
    rw [truncate_bits_of_int, toNatInt_zext b 512 (by decide), Int.toNat_natCast]
    exact bits_changeSlice_set b hjX
  simp only [add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) hcL1, is_some,
    Bool.false_eq_true, ↓reduceIte, run_bind, hlh,
    check_range_run 0 64 ((ib.toNat % 64 : Nat) : Int) (by omega) (by omega), run_pure, hcf, hreg,
    BitVec.reduceBEq, Bool.or_false]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, x86_operand_to_reg_mem]
  simp only [↓reduceIte, pure_bind, hv, show Int.toNat 8 = 8 from rfl, run_bind,
    show ((8 : Nat) : Int) = 8 from rfl]
  rw [write_rgfi_size8_run _ _ _ (by rw [get?_insert_ne (by decide)]; exact hlog)]
  simp only [gprSet_insert_rflags]
  rw [write_iptr_run hcL1 (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `REX.W 0F BA /7 ib` on a register (mod = 11), after the two-byte decode (`L` bytes up
to and including the ModRM byte; the imm8 at `pc + L`). -/
theorem btc_ba_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex modrm sib ib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 7#3) (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_bts_btr_btc_0f_ba .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ = .ok ()
      (btsPost σ (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
        (b ^^^ (1#64 <<< (ib.toNat % 64)))
        f (bool_to_bits (b.getLsbD (ib.toNat % 64))) p a s o' (pc + BitVec.ofNat 64 (L + 1)) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (by omega)
  have hcL1 := hc (L + 1) (Nat.le_refl _)
  simp only [x86_bt_bts_btr_btc_0f_ba, run_bind, select_segment_register_pfOf,
    select_operand_size_rexw hw, hmod, BitVec.reduceBEq]
  simp +decide only [operand_rm_reg8_run (Int.toNat 8) rfl _ _ _ _ _ _ _ _ _ hbase]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    rme08_fetch_run h hrip _ hib]
  have hlh : loghead_int (3 + 3) (BitVec.toNatInt ib) = ((ib.toNat % 64 : Nat) : Int) := by
    simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
    simp
  have hj : ib.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hjX : ib.toNat % 64 < 64 := by omega
  have hbit : b.getLsbD (ib.toNat % 64) = b.getLsbD (ib.toNat % 64) := rfl
  have hcf : logbit_bits ((((ib.toNat % 64 : Nat) : Int).toNat : Nat) : Int)
      (Sail.BitVec.zeroExtend b 512) = bool_to_bits (b.getLsbD (ib.toNat % 64)) := by
    rw [Int.toNat_natCast]
    exact logbit_zext b _ hj 512 (by decide)
  have hv : Sail.BitVec.truncate (bits_of_int (changeSlice_int
      (BitVec.toNatInt (Sail.BitVec.zeroExtend b 512))
      (((((ib.toNat % 64 : Nat) : Int).toNat : Nat) : Int)) 1 (b_not (BitVec.toNatInt (bool_to_bits (b.getLsbD (ib.toNat % 64)))))) 128) 64 =
      b ^^^ (1#64 <<< (ib.toNat % 64)) := by
    rw [truncate_bits_of_int, toNatInt_zext b 512 (by decide), Int.toNat_natCast]
    exact bits_changeSlice_flip b hjX hbit
  simp only [add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) hcL1, is_some,
    Bool.false_eq_true, ↓reduceIte, run_bind, hlh,
    check_range_run 0 64 ((ib.toNat % 64 : Nat) : Int) (by omega) (by omega), run_pure, hcf, hreg,
    BitVec.reduceBEq, Bool.or_false]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, x86_operand_to_reg_mem]
  simp only [↓reduceIte, pure_bind, hv, show Int.toNat 8 = 8 from rfl, run_bind,
    show ((8 : Nat) : Int) = 8 from rfl]
  rw [write_rgfi_size8_run _ _ _ (by rw [get?_insert_ne (by decide)]; exact hlog)]
  simp only [gprSet_insert_rflags]
  rw [write_iptr_run hcL1 (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `0F BA /5 ib` on a register (mod = 11), after the two-byte decode (`L` bytes up
to and including the ModRM byte; the imm8 at `pc + L`). -/
theorem bts32_ba_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex modrm sib ib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 5#3) (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_bts_btr_btc_0f_ba .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ = .ok ()
      (btsPost σ (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
        ((b.setWidth 32 ||| 1#32 <<< (ib.toNat % 32)).setWidth 64)
        f (bool_to_bits (b.getLsbD (ib.toNat % 32))) p a s o' (pc + BitVec.ofNat 64 (L + 1)) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (by omega)
  have hcL1 := hc (L + 1) (Nat.le_refl _)
  simp only [x86_bt_bts_btr_btc_0f_ba, run_bind, select_segment_register_pfOf,
    select_operand_size_norexw hw (pfOf_opr _ _), hmod, BitVec.reduceBEq]
  simp +decide only [operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hbase]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    rme08_fetch_run h hrip _ hib]
  have hlh : loghead_int (2 + 3) (BitVec.toNatInt ib) = ((ib.toNat % 32 : Nat) : Int) := by
    simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
    simp
  have hj : ib.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hjX : ib.toNat % 32 < 64 := by omega
  have hcf : logbit_bits ((((ib.toNat % 32 : Nat) : Int).toNat : Nat) : Int)
      (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512) = bool_to_bits (b.getLsbD (ib.toNat % 32)) := by
    rw [Int.toNat_natCast]
    exact logbit_zext32 b _ hj 512 (by decide)
  have hv : Sail.BitVec.truncate (bits_of_int (changeSlice_int
      (BitVec.toNatInt (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512))
      (((((ib.toNat % 32 : Nat) : Int).toNat : Nat) : Int)) 1 1) 128) 64 =
      ((b.setWidth 32).setWidth 64) ||| (1#64 <<< (ib.toNat % 32)) := by
    rw [truncate_bits_of_int, toNatInt_zext ((b.setWidth 32).setWidth 64) 512 (by decide), Int.toNat_natCast]
    exact bits_changeSlice_set ((b.setWidth 32).setWidth 64) hjX
  simp only [add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) hcL1, is_some,
    Bool.false_eq_true, ↓reduceIte, run_bind, hlh,
    check_range_run 0 64 ((ib.toNat % 32 : Nat) : Int) (by omega) (by omega), run_pure, hcf, hreg,
    BitVec.reduceBEq, Bool.or_false]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, x86_operand_to_reg_mem]
  simp only [↓reduceIte, pure_bind, hv, show Int.toNat 4 = 4 from rfl, run_bind,
    show ((4 : Nat) : Int) = 4 from rfl]
  rw [write_rgfi_size4_run _ _ _ (by rw [get?_insert_ne (by decide)]; exact hlog)]
  rw [set32_or b]
  simp only [gprSet_insert_rflags]
  rw [write_iptr_run hcL1 (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `0F BA /7 ib` on a register (mod = 11), after the two-byte decode (`L` bytes up
to and including the ModRM byte; the imm8 at `pc + L`). -/
theorem btc32_ba_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex modrm sib ib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 7#3) (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_bts_btr_btc_0f_ba .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ = .ok ()
      (btsPost σ (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2))
        ((b.setWidth 32 ^^^ 1#32 <<< (ib.toNat % 32)).setWidth 64)
        f (bool_to_bits (b.getLsbD (ib.toNat % 32))) p a s o' (pc + BitVec.ofNat 64 (L + 1)) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (by omega)
  have hcL1 := hc (L + 1) (Nat.le_refl _)
  simp only [x86_bt_bts_btr_btc_0f_ba, run_bind, select_segment_register_pfOf,
    select_operand_size_norexw hw (pfOf_opr _ _), hmod, BitVec.reduceBEq]
  simp +decide only [operand_rm_reg4_run (Int.toNat 4) rfl _ _ _ _ _ _ _ _ _ hbase]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    rme08_fetch_run h hrip _ hib]
  have hlh : loghead_int (2 + 3) (BitVec.toNatInt ib) = ((ib.toNat % 32 : Nat) : Int) := by
    simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
    simp
  have hj : ib.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hjX : ib.toNat % 32 < 64 := by omega
  have hbit : ((b.setWidth 32).setWidth 64).getLsbD (ib.toNat % 32) = b.getLsbD (ib.toNat % 32) := by
    simp only [BitVec.getLsbD_setWidth, hj, hjX, decide_true, Bool.true_and]
  have hcf : logbit_bits ((((ib.toNat % 32 : Nat) : Int).toNat : Nat) : Int)
      (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512) = bool_to_bits (b.getLsbD (ib.toNat % 32)) := by
    rw [Int.toNat_natCast]
    exact logbit_zext32 b _ hj 512 (by decide)
  have hv : Sail.BitVec.truncate (bits_of_int (changeSlice_int
      (BitVec.toNatInt (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512))
      (((((ib.toNat % 32 : Nat) : Int).toNat : Nat) : Int)) 1 (b_not (BitVec.toNatInt (bool_to_bits (b.getLsbD (ib.toNat % 32)))))) 128) 64 =
      ((b.setWidth 32).setWidth 64) ^^^ (1#64 <<< (ib.toNat % 32)) := by
    rw [truncate_bits_of_int, toNatInt_zext ((b.setWidth 32).setWidth 64) 512 (by decide), Int.toNat_natCast]
    exact bits_changeSlice_flip ((b.setWidth 32).setWidth 64) hjX hbit
  simp only [add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) hcL1, is_some,
    Bool.false_eq_true, ↓reduceIte, run_bind, hlh,
    check_range_run 0 64 ((ib.toNat % 32 : Nat) : Int) (by omega) (by omega), run_pure, hcf, hreg,
    BitVec.reduceBEq, Bool.or_false]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, x86_operand_to_reg_mem]
  simp only [↓reduceIte, pure_bind, hv, show Int.toNat 4 = 4 from rfl, run_bind,
    show ((4 : Nat) : Int) = 4 from rfl]
  rw [write_rgfi_size4_run _ _ _ (by rw [get?_insert_ne (by decide)]; exact hlog)]
  rw [set32_xor b]
  simp only [gprSet_insert_rflags]
  rw [write_iptr_run hcL1 (by
    rw [get?_insert_ne (by decide), get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]
    exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end Run

end KrakenRefinement.Model.Bts
