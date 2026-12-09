import KrakenRefinement.Model.Forms.BitCount.Spec
import KrakenRefinement.Model.Forms.Bt.Exec
import KrakenRefinement.Model.Forms.Sse.Decode
import KrakenRefinement.Model.Forms.AluReg.Imul
import KrakenRefinement.Model.Forms.NarrowMem.Store

/-!
# Stage S1, model side: `tzcnt`, `lzcnt`, `popcnt`, `bsr` on a register source

The handlers `x86_tzcnt`, `x86_lzcnt`, `x86_popcnt` (mandatory prefix `F3`, `0F BC`/`BD`/`B8`)
and `x86_bsr` (no mandatory prefix, `0F BD`) of `Out/Bit.lean`, with a register `rm` operand
(mod = 11), at operand size 8 (REX.W) and 4, after any prefix scan `pf` without a segment,
address-size or operand-size override.
* `dispatch_BC_F3`, `dispatch_BD_F3`, `dispatch_B8_F3`, `dispatch_BD_none`: the dispatch;
* `zcFlags`: the rflags of `tzcnt`, `lzcnt` and `bsr` (ZF, CF, PF, AF, SF, OF in that order);
* `tzcnt_exec_run`, `lzcnt_exec_run`: the result, then ZF (result zero) and CF (source zero),
  then four `undef_flg` draws for PF AF SF OF;
* `bsr_exec_run`: with a nonzero source the result `log2`, then ZF := 0 and five draws for
  CF PF AF SF OF; `bsr_zero_exec_run`: with a zero source no register write, ZF := 1 and the
  same draws;
* `popcnt_exec_run`: the result `bitCount`, then `write_user_rflags` with only ZF (source zero).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Sse
open KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.BitCount

-- The 64-bit lemmas carry `hopr` only so that both widths have one hypothesis list.
set_option linter.unusedVariables false

/-- The rflags `tzcnt`, `lzcnt` and `bsr` write, in their order: ZF, CF, PF, AF, SF, OF. -/
def zcFlags (f : BitVec 32) (z c p a s o : BitVec 1) : BitVec 32 :=
  _update_rflagsbits_of (_update_rflagsbits_sf (_update_rflagsbits_af (_update_rflagsbits_pf
    (_update_rflagsbits_cf (_update_rflagsbits_zf f z) c) p) a) s) o

theorem zcFlags_eq (f : BitVec 32) (z c p a s o : BitVec 1) :
    zcFlags f z c p a s o = updFlags f c p a z s o := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [zcFlags, updFlags, _update_rflagsbits_cf, _update_rflagsbits_pf,
    _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of,
    Sail.BitVec.updateSubrange, getLsbD_updateSubrange']
  by_cases h6 : i = 6
  · subst h6; simp
  · simp only [show (6 ≤ i ∧ i < 6 + (6 - 6 + 1) ∧ i < 32) = False by simp; omega, ite_false]

theorem gprSet_rflags (m : Std.ExtDHashMap Register RegisterType) (r : Reg64)
    (v : BitVec 64) : (gprSet m r v).get? .rflags = m.get? .rflags :=
  get?_gprSet_of_not_gpr m r v (fun q => by cases q <;> decide)

theorem gprSet_log (m : Std.ExtDHashMap Register RegisterType) (r : Reg64)
    (v : BitVec 64) : (gprSet m r v).get? .log_register_writes = m.get? .log_register_writes :=
  get?_gprSet_of_not_gpr m r v (fun q => by cases q <;> decide)

theorem popcntFlags_eq (f : BitVec 32) (z : BitVec 1) :
    rflagsMerge f (_update_rflagsbits_zf 0#32 z) =
      updFlags f 0#1 0#1 0#1 z 0#1 0#1 := by
  show updFlags f _ _ _ _ _ _ = _
  congr 1 <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    obtain rfl : i = 0 := by omega
  all_goals simp [_get_rflagsbits_cf, _get_rflagsbits_pf, _get_rflagsbits_af,
    _get_rflagsbits_zf, _get_rflagsbits_sf, _get_rflagsbits_of, _update_rflagsbits_zf,
    Sail.BitVec.updateSubrange, Sail.BitVec.extractLsb]
  all_goals (rw [← BitVec.getLsbD_eq_getElem, getLsbD_updateSubrange']; simp)

theorem ite_bits (b : Bool) : (if b = true then 1#1 else 0#1) = bool_to_bits b := by
  cases b <;> rfl

variable [SailChoice]

/-- The model state after a bit count: GPR `d` := `v`, rflags `F`, rip, choice state. -/
abbrev bcPost (σ : XState) (d : Reg64) (v : BitVec 64) (F : BitVec 32) (pc : BitVec 64)
    (cs : SailChoice.src.α) : XState :=
  { σ with regs := ((gprSet σ.regs d v).insert .rflags F).insert .rip pc, choiceState := cs }

set_option hygiene false in
/-- The proof of `tzcnt_exec_run` and its siblings: `H` the handler, `S` the operand-size lemma,
`sz` the operand size, `R` the operand read, `E` the result lemma, `Wr` the register write, `x`
the source value. -/
local macro "bc_zc_exec" H:ident S:term:max sz:num R:ident E:ident Wr:ident x:term:max :
    tactic => `(tactic| (
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (Nat.le_refl _)
  have hS := $S
  simp only [$H:ident, run_bind, hS, check_range_run 2 8 $sz (by decide) (by decide),
    select_segment_register_pf hseg hadr, hmod]
  simp +decide only [$R:ident (Int.toNat $sz) rfl _ _ _ _ _ _ _ _ _ ha]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind]
  have e3 : (ash_left_int $sz 3).toNat = 8 * $sz := by decide
  have e4 : (BitVec.toNatInt (Sail.BitVec.zeroExtend $x 512)).toNat = ($x).toNat := by
    have hx : ($x).toNat < 2 ^ 512 :=
      Nat.lt_of_lt_of_le ($x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
    rw [BitVec.toNatInt, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
    rfl
  have e5 : (Sail.BitVec.zeroExtend $x 512 == 0#512) = ($x == 0) := by
    simp only [Sail.BitVec.zeroExtend]
    cases hz : ($x == 0) <;> simp_all <;> bv_omega
  simp only [e3, e4, e5, $E:ident _ _ (show 8 * $sz < 1024 by decide), run_pure,
    bits_of_int_natCast, $Wr:ident _ _ _ hlog]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, gprSet_rflags, hf]
  rw [write_iptr_run hcL (by rw [get?_insert_ne (by decide), gprSet_log]; exact hlog)]
  simp only [ite_bits]
  exact ⟨_, _, _, _, _, rfl⟩))

theorem tzcnt_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_tzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBC#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (BitVec.ofNat 64 (tzFrom
          a.toNat 64 0))
        (zcFlags f (bool_to_bits (tzFrom a.toNat 64 0 == 0)) (bool_to_bits (a == 0)) p ac s o)
        (pc + BitVec.ofNat 64 L) cs) := by
  bc_zc_exec x86_tzcnt (select_operand_size_rexw hw) 8 operand_rm_reg8_run tzcnt_eq
      write_rgfi_size8_run a

theorem tzcnt32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_tzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBC#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (((BitVec.ofNat 64 (tzFrom
          ((a.setWidth 32).setWidth 64).toNat 32 0)).setWidth 32).setWidth 64)
        (zcFlags f (bool_to_bits (tzFrom ((a.setWidth 32).setWidth 64).toNat 32 0 == 0))
            (bool_to_bits (((a.setWidth 32).setWidth 64) == 0)) p ac s o)
        (pc + BitVec.ofNat 64 L) cs) := by
  bc_zc_exec x86_tzcnt (select_operand_size_norexw hw hopr) 4 operand_rm_reg4_run tzcnt_eq
      write_rgfi_size4_run ((a.setWidth 32).setWidth 64)

theorem lzcnt_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_lzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (BitVec.ofNat 64 (lzFrom
          a.toNat 64 64))
        (zcFlags f (bool_to_bits (lzFrom a.toNat 64 64 == 0)) (bool_to_bits (a == 0)) p ac s o)
        (pc + BitVec.ofNat 64 L) cs) := by
  bc_zc_exec x86_lzcnt (select_operand_size_rexw hw) 8 operand_rm_reg8_run lzcnt_eq
      write_rgfi_size8_run a

theorem lzcnt32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_lzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (((BitVec.ofNat 64 (lzFrom
          ((a.setWidth 32).setWidth 64).toNat 32 32)).setWidth 32).setWidth 64)
        (zcFlags f (bool_to_bits (lzFrom ((a.setWidth 32).setWidth 64).toNat 32 32 == 0))
            (bool_to_bits (((a.setWidth 32).setWidth 64) == 0)) p ac s o)
        (pc + BitVec.ofNat 64 L) cs) := by
  bc_zc_exec x86_lzcnt (select_operand_size_norexw hw hopr) 4 operand_rm_reg4_run lzcnt_eq
      write_rgfi_size4_run ((a.setWidth 32).setWidth 64)

set_option hygiene false in
/-- The proof of `popcnt_exec_run` and `popcnt32_exec_run`; arguments as `bc_zc_exec`. -/
local macro "bc_pop_exec" H:ident S:term:max sz:num R:ident Wr:ident x:term:max : tactic =>
    `(tactic| (
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (Nat.le_refl _)
  have hS := $S
  simp only [$H:ident, run_bind, hS, check_range_run 2 8 $sz (by decide) (by decide),
    select_segment_register_pf hseg hadr, hmod]
  simp +decide only [$R:ident (Int.toNat $sz) rfl _ _ _ _ _ _ _ _ _ ha]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind]
  have hx : ($x).toNat < 2 ^ 512 :=
    Nat.lt_of_lt_of_le ($x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  have e4 : BitVec.toNatInt (Sail.BitVec.zeroExtend $x 512) = ((($x).toNat : Nat) : Int) := by
    rw [BitVec.toNatInt, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
    rfl
  have e5 : (Sail.BitVec.zeroExtend $x 512 == 0#512) = ($x == 0) := by
    simp only [Sail.BitVec.zeroExtend]
    cases hz : ($x == 0) <;> simp_all <;> bv_omega
  simp only [e4, e5, logcount_int_ofNat, bits_of_int_natCast, $Wr:ident _ _ _ hlog, run_pure]
  have hm : Mk_rflagsbits 0x00000000#32 = 0#32 := rfl
  have hf' := gprSet_rflags σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
  simp only [hm]
  rw [write_user_rflags_run (σ := { σ with regs := gprSet _ _ _ }) _ ((hf' _).trans hf)]
  simp only []
  rw [write_iptr_run hcL (by rw [get?_insert_ne (by decide), gprSet_log]; exact hlog),
    popcntFlags_eq]))

set_option hygiene false in
/-- The proof of `bsr_exec_run` and `bsr32_exec_run` (nonzero source `hz`); arguments as
`bc_zc_exec`. -/
local macro "bc_bsr_exec" H:ident S:term:max sz:num R:ident Wr:ident x:term:max : tactic =>
    `(tactic| (
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (Nat.le_refl _)
  have hS := $S
  simp only [$H:ident, run_bind, hS,
    select_segment_register_pf hseg hadr, hmod]
  simp +decide only [$R:ident (Int.toNat $sz) rfl _ _ _ _ _ _ _ _ _ ha]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind]
  have hx : ($x).toNat < 2 ^ 512 :=
    Nat.lt_of_lt_of_le ($x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  have e4 : BitVec.toNatInt (Sail.BitVec.zeroExtend $x 512) = ((($x).toNat : Nat) : Int) := by
    rw [BitVec.toNatInt, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
    rfl
  have e5 : (Sail.BitVec.zeroExtend $x 512 == 0#512) = ($x == 0) := by
    simp only [Sail.BitVec.zeroExtend]
    cases hz : ($x == 0) <;> simp_all <;> bv_omega
  have hpos : 0 < ($x).toNat := by
    rcases Nat.eq_zero_or_pos ($x).toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hz
    · exact h0
  have hlt : ($x).toNat < 2 ^ 1024 :=
    Nat.lt_of_lt_of_le ($x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  simp only [e4, e5, show ($x == 0) = false by simpa using hz, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, run_bind, bsr_eq _ hpos hlt, run_pure, bits_of_int_natCast,
    $Wr:ident _ _ _ hlog]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, gprSet_rflags, hf]
  rw [write_iptr_run hcL (by rw [get?_insert_ne (by decide), gprSet_log]; exact hlog)]
  simp only [ite_bits]
  exact ⟨_, _, _, _, _, _, rfl⟩))

set_option hygiene false in
/-- The proof of `bsr_zero_exec_run` and `bsr32_zero_exec_run` (zero source `hz`). -/
local macro "bc_bsr0_exec" H:ident S:term:max sz:num R:ident x:term:max : tactic =>
    `(tactic| (
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (Nat.le_refl _)
  have hS := $S
  simp only [$H:ident, run_bind, hS,
    select_segment_register_pf hseg hadr, hmod]
  simp +decide only [$R:ident (Int.toNat $sz) rfl _ _ _ _ _ _ _ _ _ ha]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind]
  have hx : ($x).toNat < 2 ^ 512 :=
    Nat.lt_of_lt_of_le ($x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  have e4 : BitVec.toNatInt (Sail.BitVec.zeroExtend $x 512) = ((($x).toNat : Nat) : Int) := by
    rw [BitVec.toNatInt, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
    rfl
  have e5 : (Sail.BitVec.zeroExtend $x 512 == 0#512) = ($x == 0) := by
    simp only [Sail.BitVec.zeroExtend]
    cases hz : ($x == 0) <;> simp_all <;> bv_omega
  simp only [e5, show ($x == 0) = true by simpa using hz, ↓reduceIte, run_bind]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, hf]
  rw [write_iptr_run hcL (by rw [get?_insert_ne (by decide)]; exact hlog)]
  simp only [ite_bits]
  exact ⟨_, _, _, _, _, _, rfl⟩))

/-- `popcnt` (64-bit) on a register: the bit count; CF PF AF SF OF cleared, ZF = source zero. -/
theorem popcnt_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (BitVec.ofNat 64 (bitCount
          a.toNat))
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (a == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 L) σ.choiceState) := by
  bc_pop_exec x86_popcnt (select_operand_size_rexw hw) 8 operand_rm_reg8_run write_rgfi_size8_run a

/-- `popcnt` (32-bit) on a register: the bit count; CF PF AF SF OF cleared, ZF = source zero. -/
theorem popcnt32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (((BitVec.ofNat 64
          (bitCount ((a.setWidth 32).setWidth 64).toNat)).setWidth 32).setWidth 64)
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (((a.setWidth 32).setWidth 64) == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 L) σ.choiceState) := by
  bc_pop_exec x86_popcnt (select_operand_size_norexw hw hopr) 4 operand_rm_reg4_run
      write_rgfi_size4_run ((a.setWidth 32).setWidth 64)

/-- `bsr` (64-bit) on a nonzero register source: the index of the highest set bit, ZF := 0,
CF PF AF SF OF drawn. -/
theorem bsr_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) (hz : a
        ≠ 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (BitVec.ofNat 64 (Nat.log2
          a.toNat))
        (zcFlags f 0#1 c p ac s o) (pc + BitVec.ofNat 64 L) cs) := by
  bc_bsr_exec x86_bsr (select_operand_size_rexw hw) 8 operand_rm_reg8_run write_rgfi_size8_run a

/-- `bsr` (64-bit) on a zero register source: no register write, ZF := 1, CF PF AF SF OF
drawn. -/
theorem bsr_zero_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = true) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) (hz : a
        = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip (pc + BitVec.ofNat
            64 L)
        choiceState := cs } := by
  bc_bsr0_exec x86_bsr (select_operand_size_rexw hw) 8 operand_rm_reg8_run a

/-- `bsr` (32-bit) on a nonzero register source: the index of the highest set bit, ZF := 0,
CF PF AF SF OF drawn. -/
theorem bsr32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) (hz :
        ((a.setWidth 32).setWidth 64) ≠ 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (((BitVec.ofNat 64
          (Nat.log2 ((a.setWidth 32).setWidth 64).toNat)).setWidth 32).setWidth 64)
        (zcFlags f 0#1 c p ac s o) (pc + BitVec.ofNat 64 L) cs) := by
  bc_bsr_exec x86_bsr (select_operand_size_norexw hw hopr) 4 operand_rm_reg4_run
      write_rgfi_size4_run ((a.setWidth 32).setWidth 64)

/-- `bsr` (32-bit) on a zero register source: no register write, ZF := 1, CF PF AF SF OF
drawn. -/
theorem bsr32_zero_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a) (hz :
        ((a.setWidth 32).setWidth 64) = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip (pc + BitVec.ofNat
            64 L)
        choiceState := cs } := by
  bc_bsr0_exec x86_bsr (select_operand_size_norexw hw hopr) 4 operand_rm_reg4_run ((a.setWidth
      32).setWidth 64)

set_option maxRecDepth 4000 in
theorem dispatch_BC_F3_raw (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0xBC#8 modrm sib =
      (do if (((0xF0#8 == (_get_prefixes_lck pf))) : Bool) then x86_fault "(:UD)" else pure ()
          x86_tzcnt pm sr tr pf rex 0xBC#8 modrm sib) := rfl

theorem dispatch_BC_F3 {pm sr tr pf rex modrm sib} (hlck : _get_prefixes_lck pf = 0) (σ : XState) :
    (two_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0xBC#8 modrm sib).run σ =
      (x86_tzcnt pm sr tr pf rex 0xBC#8 modrm sib).run σ := by
  rw [dispatch_BC_F3_raw, hlck]; simp

set_option maxRecDepth 4000 in
theorem dispatch_BD_F3_raw (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0xBD#8 modrm sib =
      (do if (((0xF0#8 == (_get_prefixes_lck pf))) : Bool) then x86_fault "(:UD)" else pure ()
          x86_lzcnt pm sr tr pf rex 0xBD#8 modrm sib) := rfl

theorem dispatch_BD_F3 {pm sr tr pf rex modrm sib} (hlck : _get_prefixes_lck pf = 0) (σ : XState) :
    (two_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0xBD#8 modrm sib).run σ =
      (x86_lzcnt pm sr tr pf rex 0xBD#8 modrm sib).run σ := by
  rw [dispatch_BD_F3_raw, hlck]; simp

set_option maxRecDepth 4000 in
theorem dispatch_B8_F3_raw (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0xB8#8 modrm sib =
      (do if ((((feature_flags_fn [":POPCNT"]) == 0) || (0xF0#8 == (_get_prefixes_lck pf))) :
          Bool) then x86_fault "(:UD)" else pure ()
          x86_popcnt pm sr tr pf rex 0xB8#8 modrm sib) := rfl

theorem dispatch_B8_F3 {pm sr tr pf rex modrm sib} (hlck : _get_prefixes_lck pf = 0) (σ : XState) :
    (two_byte_opcode_execute pm sr tr pf 0xF3#8 rex 0xB8#8 modrm sib).run σ =
      (x86_popcnt pm sr tr pf rex 0xB8#8 modrm sib).run σ := by
  rw [dispatch_B8_F3_raw, hlck]; simp [feature_flags_fn, feature_flag_fn]

set_option maxRecDepth 4000 in
theorem dispatch_BD_none_raw (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x00#8 rex 0xBD#8 modrm sib =
      (do if (((0xF0#8 == (_get_prefixes_lck pf))) : Bool) then x86_fault "(:UD)" else pure ()
          x86_bsr pm sr tr pf rex 0xBD#8 modrm sib) := rfl

theorem dispatch_BD_none {pm sr tr pf rex modrm sib} (hlck : _get_prefixes_lck pf = 0) (σ :
    XState) :
    (two_byte_opcode_execute pm sr tr pf 0x00#8 rex 0xBD#8 modrm sib).run σ =
      (x86_bsr pm sr tr pf rex 0xBD#8 modrm sib).run σ := by
  rw [dispatch_BD_none_raw, hlck]; simp

end KrakenRefinement.Model.BitCount
