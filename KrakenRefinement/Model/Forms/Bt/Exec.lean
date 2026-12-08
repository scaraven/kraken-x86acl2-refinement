import KrakenRefinement.Model.Forms.ExtMisc.Movsx
import KrakenRefinement.Model.Forms.Unary2.Mul

/-!
# Stage E11 (`S_bt`), model side: `bt r, r` (`0F A3 /r`) and `bt r, imm8` (`0F BA /4 ib`)

`x86_bt_0f_a3` (`Out/Bit.lean:42-115`) and `x86_bt_bts_btr_btc_0f_ba` (`Out/Bit.lean:371-441`,
`reg` = 4) on a register base (mod = 11), operand size 8 (REX.W) or 4: CF := the selected bit of
the base, the offset taken modulo the width; then PF, AF, SF, OF from four `undef_flg` draws, in
that order. ZF is not written.
* `btFlags`: that rflags update; `btFlags_eq` puts it in `updFlags` form with ZF kept;
* `dispatch_A3`, `dispatch_BA4`: `two_byte_opcode_execute` on `A3`, and on `BA` with `reg` = 4;
* `bt_a3_exec_run`, `bt_ba_exec_run` (REX.W) and `bt32_a3_exec_run`, `bt32_ba_exec_run`: the
  handlers after the two-byte decode, the four drawn bits and the final choice state stated
  existentially. The 64-bit offset is the register (or imm8) mod 64; the 32-bit one its low 32
  bits (or the imm8) mod 32, the base read as its low 32 bits.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Model.Bt

/-- The rflags `bt` writes: CF, PF, AF, SF, OF (ZF untouched). -/
def btFlags (f : BitVec 32) (c p a s o : BitVec 1) : BitVec 32 :=
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_af (_update_rflagsbits_pf
    (_update_rflagsbits_cf f c) p) a) s) o

theorem btFlags_eq (f : BitVec 32) (c p a s o : BitVec 1) :
    btFlags f c p a s o = updFlags f c p a (bool_to_bits (f.getLsbD 6)) s o := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [btFlags, updFlags, _update_rflagsbits_cf, _update_rflagsbits_pf,
    _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of,
    Sail.BitVec.updateSubrange, getLsbD_updateSubrange']
  by_cases h6 : i = 6
  · subst h6; cases f.getLsbD 6 <;> simp [bool_to_bits]
  · simp only [show (6 ≤ i ∧ i < 7 ∧ i < 32) = False by simp; omega, ite_false]

theorem mod_natCast (y m : Nat) (hm : 0 < m) : mod (y : Int) (m : Int) = ((y % m : Nat) : Int) := by
  have hf : floor2 (y : Int) (m : Int) = ((y / m : Nat) : Int) := by
    simp only [floor2, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg y),
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg y)]
    have h1 : (m : Int) > 0 := by omega
    have h2 : (y : Int) % (m : Int) ≥ 0 := by omega
    simp [h2]; omega
  simp only [mod, hf]
  push_cast
  rw [Int.emod_def, Int.mul_comm]

theorem logbit_zext {n : Nat} (b : BitVec n) (j : Nat) (hj : j < n) (k : Nat) (hk : n ≤ k) :
    logbit_bits (j : Int) (Sail.BitVec.zeroExtend b k) = bool_to_bits (b.getLsbD j) := by
  have hc : ((0 ≤b (j : Int)) &&
      ((j : Int) <b (Sail.BitVec.length (Sail.BitVec.zeroExtend b k) : Int))) = true := by
    simp only [Sail.BitVec.length]
    simp; omega
  simp only [logbit_bits, hc, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by simp at hi; omega
  rw [show (j : Int).toNat = j by simp, ExtMisc.join1_access _ _ (by omega)]
  simp only [Sail.BitVec.zeroExtend, BitVec.getLsbD_setWidth, show j < k by omega, decide_true,
    Bool.true_and]
  cases b.getLsbD j <;> simp [bool_to_bits]

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_A3 (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xA3#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_bt_0f_a3 pm sr tr pf rex 0xA3#8 modrm sib) := rfl


/-- The `0F BA` group dispatch (`TwoByte:9384-9416`), as written there. -/
def baChain (pm : proc_mode) (sr tr : BitVec 48) (pf : BitVec 52) (rex op modrm sib : BitVec 8) :
    SailM Unit :=
  if ((_get_modr_m_reg modrm) == 0b100#3 : Bool) then do
    if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
    x86_bt_bts_btr_btc_0f_ba pm sr tr pf rex op modrm sib
  else if ((_get_modr_m_reg modrm) == 0b101#3 : Bool) then do
    if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool) then
      x86_fault "(:UD)" else pure ()
    x86_bt_bts_btr_btc_0f_ba pm sr tr pf rex op modrm sib
  else if ((_get_modr_m_reg modrm) == 0b110#3 : Bool) then do
    if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool) then
      x86_fault "(:UD)" else pure ()
    x86_bt_bts_btr_btc_0f_ba pm sr tr pf rex op modrm sib
  else if ((_get_modr_m_reg modrm) == 0b111#3 : Bool) then do
    if ((((_get_modr_m_mod modrm) == 0b11#2) && (0xF0#8 == (_get_prefixes_lck pf))) : Bool) then
      x86_fault "(:UD)" else pure ()
    x86_bt_bts_btr_btc_0f_ba pm sr tr pf rex op modrm sib
  else x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"

set_option maxRecDepth 4000 in
theorem dispatch_BA_raw (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xBA#8 modrm sib =
      baChain pm sr tr pf rex 0xBA#8 modrm sib := rfl

theorem dispatch_BA4 {pm sr tr pf mp rex modrm sib} (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 4#3) :
    two_byte_opcode_execute pm sr tr pf mp rex 0xBA#8 modrm sib =
      x86_bt_bts_btr_btc_0f_ba pm sr tr pf rex 0xBA#8 modrm sib := by
  rw [dispatch_BA_raw]; simp [baChain, hreg, hlck]

/-- The model state after `bt`: rflags `btFlags f c p a s o`, rip, choice state. -/
abbrev btPost (σ : XState) (f : BitVec 32) (c p a s o : BitVec 1) (pc : BitVec 64)
    (cs : SailChoice.src.α) : XState :=
  { σ with regs := (σ.regs.insert .rflags (btFlags f c p a s o)).insert .rip pc
           choiceState := cs }

/-- `REX.W 0F A3 /r` on a register (mod = 11), after the two-byte decode. -/
theorem bt_a3_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b o : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    (hoff : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some o) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_0f_a3 .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xA3#8 modrm sib).run σ = .ok ()
      (btPost σ f (bool_to_bits (b.getLsbD (o.toNat % 64))) p a s o' (pc + BitVec.ofNat 64 L)
        cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [x86_bt_0f_a3, run_bind, select_segment_register_pfOf,
    alignment_checking_enabled_p_run h, select_operand_size_rexw hw, rgfi_size8_run, hoff, hmod,
    BitVec.reduceBEq, ↓reduceIte, run_pure, e2]
  have hcL := hc L (Nat.le_refl _)
  have hcf : logbit_bits (mod (BitVec.toNatInt o) (ash_left_int 8 3))
      (Sail.BitVec.zeroExtend b 256) = bool_to_bits (b.getLsbD (o.toNat % 64)) := by
    rw [show ash_left_int 8 3 = ((64 : Nat) : Int) from rfl, BitVec.toNatInt,
      show Int.ofNat o.toNat = ((o.toNat : Nat) : Int) from rfl, mod_natCast _ _ (by decide)]
    exact logbit_zext b _ (Nat.mod_lt _ (by decide)) 256 (by decide)
  simp only [add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size8_run, hbase, run_pure, hcf]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcL (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩


/-- `REX.W 0F BA /4 ib` on a register (mod = 11), after the two-byte decode (`L` bytes up to and
including the ModRM byte; the imm8 at `pc + L`). -/
theorem bt_ba_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex modrm sib ib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 4#3) (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_bts_btr_btc_0f_ba .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ = .ok ()
      (btPost σ f (bool_to_bits (b.getLsbD (ib.toNat % 64))) p a s o'
        (pc + BitVec.ofNat 64 (L + 1)) cs) := by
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
  have hcf : logbit_bits (((ib.toNat % 64 : Nat) : Int).toNat : Int)
      (Sail.BitVec.zeroExtend b 512) = bool_to_bits (b.getLsbD (ib.toNat % 64)) := by
    rw [Int.toNat_natCast]
    exact logbit_zext b _ (Nat.mod_lt _ (by decide)) 512 (by decide)
  simp only [add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) hcL1, is_some,
    Bool.false_eq_true, ↓reduceIte, run_bind, hlh,
    check_range_run 0 64 ((ib.toNat % 64 : Nat) : Int) (by omega) (by omega), run_pure, hcf, hreg,
    BitVec.reduceBEq,
    Bool.or_false]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcL1 (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩


omit [SailChoice] in
theorem logbit_zext32 (b : BitVec 64) (j : Nat) (hj : j < 32) (k : Nat) (hk : 64 ≤ k) :
    logbit_bits (j : Int) (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) k) =
      bool_to_bits (b.getLsbD j) := by
  rw [logbit_zext _ j (by omega) k hk]
  simp [hj, show j < 64 by omega]

/-- `0F A3 /r` without REX.W on a register (mod = 11), after the two-byte decode. -/
theorem bt32_a3_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b o : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    (hoff : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some o) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_0f_a3 .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xA3#8 modrm sib).run σ = .ok ()
      (btPost σ f (bool_to_bits (b.getLsbD ((o.setWidth 32).toNat % 32))) p a s o'
        (pc + BitVec.ofNat 64 L) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [x86_bt_0f_a3, run_bind, select_segment_register_pfOf,
    alignment_checking_enabled_p_run h, select_operand_size_norexw hw (pfOf_opr _ _),
    rgfi_size4_run, hoff, hmod, BitVec.reduceBEq, ↓reduceIte, run_pure, e2]
  have hcL := hc L (Nat.le_refl _)
  have hcf : logbit_bits (mod (BitVec.toNatInt ((o.setWidth 32).setWidth 64)) (ash_left_int 4 3))
      (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 256) =
      bool_to_bits (b.getLsbD ((o.setWidth 32).toNat % 32)) := by
    rw [show ash_left_int 4 3 = ((32 : Nat) : Int) from rfl, BitVec.toNatInt,
      show Int.ofNat ((o.setWidth 32).setWidth 64).toNat =
        (((o.setWidth 32).toNat : Nat) : Int) by simp; omega, mod_natCast _ _ (by decide)]
    exact logbit_zext32 b _ (Nat.mod_lt _ (by decide)) 256 (by decide)
  simp only [add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, rgfi_size4_run, hbase, run_pure, hcf]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcL (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `0F BA /4 ib` without REX.W on a register (mod = 11), after the two-byte decode. -/
theorem bt32_ba_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) (pn : BitVec 4)
    {rex modrm sib ib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 4#3) (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_bts_btr_btc_0f_ba .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ = .ok ()
      (btPost σ f (bool_to_bits (b.getLsbD (ib.toNat % 32))) p a s o'
        (pc + BitVec.ofNat 64 (L + 1)) cs) := by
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
  have hcf : logbit_bits (((ib.toNat % 32 : Nat) : Int).toNat : Int)
      (Sail.BitVec.zeroExtend ((b.setWidth 32).setWidth 64) 512) =
      bool_to_bits (b.getLsbD (ib.toNat % 32)) := by
    rw [Int.toNat_natCast]
    exact logbit_zext32 b _ (Nat.mod_lt _ (by decide)) 512 (by decide)
  simp only [add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) hcL1, is_some,
    Bool.false_eq_true, ↓reduceIte, run_bind, hlh,
    check_range_run 0 64 ((ib.toNat % 32 : Nat) : Int) (by omega) (by omega), run_pure, hcf, hreg,
    BitVec.reduceBEq, Bool.or_false]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcL1 (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.Bt
