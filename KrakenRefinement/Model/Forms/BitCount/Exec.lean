import KrakenRefinement.Model.Forms.BitCount.Spec
import KrakenRefinement.Model.Forms.Bt.Exec
import KrakenRefinement.Model.Forms.Sse.Decode
import KrakenRefinement.Model.Forms.AluReg.Imul
import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Forms.Rot816.Grp2
import KrakenRefinement.Model.Forms.Narrow.Regs
import KrakenRefinement.Model.Forms.NarrowMem.Movzx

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
local macro "bc_zc_exec" H:ident S:term:max sz:num R:ident E:ident Wr:term:max x:term:max :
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
    bits_of_int_natCast, $Wr:term]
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
      (write_rgfi_size8_run _ _ _ hlog) a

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
      (write_rgfi_size4_run _ _ _ hlog) ((a.setWidth 32).setWidth 64)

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
      (write_rgfi_size8_run _ _ _ hlog) a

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
      (write_rgfi_size4_run _ _ _ hlog) ((a.setWidth 32).setWidth 64)

set_option hygiene false in
/-- The proof of `popcnt_exec_run` and `popcnt32_exec_run`; arguments as `bc_zc_exec`. -/
local macro "bc_pop_exec" H:ident S:term:max sz:num R:ident Wr:term:max x:term:max : tactic =>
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
  simp only [e4, e5, logcount_int_ofNat, bits_of_int_natCast, $Wr:term, run_pure]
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
local macro "bc_bsr_exec" H:ident S:term:max sz:num R:ident Wr:term:max x:term:max : tactic =>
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
    $Wr:term]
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
  bc_pop_exec x86_popcnt (select_operand_size_rexw hw) 8 operand_rm_reg8_run
    (write_rgfi_size8_run _ _ _ hlog) a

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
      (write_rgfi_size4_run _ _ _ hlog) ((a.setWidth 32).setWidth 64)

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
  bc_bsr_exec x86_bsr (select_operand_size_rexw hw) 8 operand_rm_reg8_run
    (write_rgfi_size8_run _ _ _ hlog) a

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
      (write_rgfi_size4_run _ _ _ hlog) ((a.setWidth 32).setWidth 64)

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

/-! ## Operand size 2 (`66`)

`66 F3 [REX] 0F BC|BD|B8 /r` and `66 [REX] 0F BD /r`. The model records `66` in `opr` and `F3` in
`rep`; `rep` decides the mandatory prefix (`F3`), and at `BD` the `66` alone gives none. The
result goes to the low 16 bits of the destination (`mergeLow16`); the upper 48 bits stay. -/

/-- The prefix vector after a scan of `66 F3` ending at opcode `op`, `n` bytes scanned. -/
def pf66F3 (op : BitVec 8) (n : BitVec 4) : BitVec 52 :=
  _update_prefixes_num (_update_prefixes_nxt
    (_update_prefixes_rep (_update_prefixes_opr 0#52 0x66#8) 0xF3#8) op) n

macro "pf66F3_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [pf66F3, _get_prefixes_lck, _get_prefixes_num, _get_prefixes_nxt,
    _get_prefixes_adr, _get_prefixes_seg, _get_prefixes_opr, _get_prefixes_rep,
    _update_prefixes_num, _update_prefixes_nxt, _update_prefixes_opr, _update_prefixes_rep,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb]
  try (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega)))

omit [SailChoice] in
theorem pf66F3_lck (op n) : _get_prefixes_lck (pf66F3 op n) = 0 := by pf66F3_field
omit [SailChoice] in
theorem pf66F3_num (op n) : _get_prefixes_num (pf66F3 op n) = n := by pf66F3_field
omit [SailChoice] in
theorem pf66F3_nxt (op n) : _get_prefixes_nxt (pf66F3 op n) = op := by pf66F3_field
omit [SailChoice] in
theorem pf66F3_adr (op n) : _get_prefixes_adr (pf66F3 op n) = 0 := by pf66F3_field
omit [SailChoice] in
theorem pf66F3_seg (op n) : _get_prefixes_seg (pf66F3 op n) = 0 := by pf66F3_field
omit [SailChoice] in
theorem pf66F3_opr (op n) : _get_prefixes_opr (pf66F3 op n) = 0x66#8 := by pf66F3_field
omit [SailChoice] in
theorem pf66F3_rep (op n) : _get_prefixes_rep (pf66F3 op n) = 0xF3#8 := by pf66F3_field

theorem pre_66_F3_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x66#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xF3#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pf66F3 op 2#4, 0#8) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [get_prefixes, NopAlign.get_prefixes_66_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    Sse.get_prefixes_F3_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb2 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre_66_F3_rex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x66#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xF3#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some rex)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pf66F3 op 3#4, rex) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  have hc3 := hc 3 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [show pc + BitVec.ofNat 64 3 = pc + 1#64 + 1#64 + 1#64 by bv_omega] at hc3 hb3
  rw [get_prefixes, NopAlign.get_prefixes_66_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    Sse.get_prefixes_F3_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    get_prefixes_rex_run h hrip hc2 hc3 hb2 hr1 hr2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb3 hcode hnrex _ (by decide) _ (by decide)]
  rfl

/-- `tzcnt` (16-bit) on a register: the low word of the destination := the count. -/
theorem tzcnt16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a old : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_tzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBC#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (Narrow.mergeLow16 old
          ((BitVec.ofNat 64 (tzFrom ((a.setWidth 16).setWidth 64).toNat 16 0)).setWidth 16))
        (zcFlags f (bool_to_bits (tzFrom ((a.setWidth 16).setWidth 64).toNat 16 0 == 0))
            (bool_to_bits (((a.setWidth 16).setWidth 64) == 0)) p ac s o)
        (pc + BitVec.ofNat 64 L) cs) := by
  bc_zc_exec x86_tzcnt (Rot816.select_operand_size_66 hw hopr) 2 Rot816.operand_rm_reg2_run
      tzcnt_eq (Narrow.write_rgfi_size2_run _ _ _ hlog hold) ((a.setWidth 16).setWidth 64)

/-- `lzcnt` (16-bit) on a register. -/
theorem lzcnt16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a old : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_lzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (Narrow.mergeLow16 old
          ((BitVec.ofNat 64 (lzFrom ((a.setWidth 16).setWidth 64).toNat 16 16)).setWidth 16))
        (zcFlags f (bool_to_bits (lzFrom ((a.setWidth 16).setWidth 64).toNat 16 16 == 0))
            (bool_to_bits (((a.setWidth 16).setWidth 64) == 0)) p ac s o)
        (pc + BitVec.ofNat 64 L) cs) := by
  bc_zc_exec x86_lzcnt (Rot816.select_operand_size_66 hw hopr) 2 Rot816.operand_rm_reg2_run
      lzcnt_eq (Narrow.write_rgfi_size2_run _ _ _ hlog hold) ((a.setWidth 16).setWidth 64)

/-- `popcnt` (16-bit) on a register. -/
theorem popcnt16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a old : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (Narrow.mergeLow16 old
          ((BitVec.ofNat 64 (bitCount ((a.setWidth 16).setWidth 64).toNat)).setWidth 16))
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (((a.setWidth 16).setWidth 64) == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 L) σ.choiceState) := by
  bc_pop_exec x86_popcnt (Rot816.select_operand_size_66 hw hopr) 2 Rot816.operand_rm_reg2_run
      (Narrow.write_rgfi_size2_run _ _ _ hlog hold) ((a.setWidth 16).setWidth 64)

/-- `bsr` (16-bit) on a nonzero register source. -/
theorem bsr16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a old : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old)
    (hz : ((a.setWidth 16).setWidth 64) ≠ 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) (Narrow.mergeLow16 old
          ((BitVec.ofNat 64 (Nat.log2 ((a.setWidth 16).setWidth 64).toNat)).setWidth 16))
        (zcFlags f 0#1 c p ac s o) (pc + BitVec.ofNat 64 L) cs) := by
  bc_bsr_exec x86_bsr (Rot816.select_operand_size_66 hw hopr) 2 Rot816.operand_rm_reg2_run
      (Narrow.write_rgfi_size2_run _ _ _ hlog hold) ((a.setWidth 16).setWidth 64)

/-- `bsr` (16-bit) on a zero register source: no register write. -/
theorem bsr16_zero_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat)
    (hL : L ≤ 15) (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {a : BitVec 64}
    (ha : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some a)
    (hz : ((a.setWidth 16).setWidth 64) = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip
          (pc + BitVec.ofNat 64 L)
        choiceState := cs } := by
  bc_bsr0_exec x86_bsr (Rot816.select_operand_size_66 hw hopr) 2 Rot816.operand_rm_reg2_run
    ((a.setWidth 16).setWidth 64)

/-! ## Any source operand (memory)

The same handlers with the source operand abstracted: `hrd` is the operand read (for every
segment the handler can select), which consumes `n` displacement bytes after the `L` bytes up to
and including ModRM/SIB and yields `x` zero-extended. The memory forms instantiate `hrd` with
`operand_mem_run`. -/

set_option hygiene false in
/-- `bc_zc_exec` with the operand read `hrd`. -/
local macro "bcm_zc_exec" H:ident S:term:max sz:num E:ident Wr:term:max : tactic => `(tactic| (
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hS := $S
  simp only [$H:ident, run_bind, hS, check_range_run 2 8 $sz (by decide) (by decide),
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq]
  simp only [show Int.toNat $sz = $sz from rfl, hrd _ (seg_ok _)]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcL',
    check_instruction_length_ok (L + n) hLn hc0 hcL', is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind]
  have hx : (x).toNat < 2 ^ 512 :=
    Nat.lt_of_lt_of_le (x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  have e5 : (Sail.BitVec.zeroExtend x 512 == 0#512) = (x == 0) := by
    simp only [Sail.BitVec.zeroExtend]
    cases hz : (x == 0) <;> simp_all <;> bv_omega
  have e3 : (ash_left_int $sz 3).toNat = 8 * $sz := by decide
  have e4 : (BitVec.toNatInt (Sail.BitVec.zeroExtend x 512)).toNat = (x).toNat := by
    rw [BitVec.toNatInt, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
    rfl
  simp only [e3, e4, e5, $E:ident _ _ (show 8 * $sz < 1024 by decide), run_pure,
    bits_of_int_natCast, $Wr:term]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, gprSet_rflags, hf]
  rw [write_iptr_run hcL' (by rw [get?_insert_ne (by decide), gprSet_log]; exact hlog)]
  simp only [ite_bits]
  exact ⟨_, _, _, _, _, rfl⟩))

set_option hygiene false in
/-- `bc_pop_exec` with the operand read `hrd`. -/
local macro "bcm_pop_exec" H:ident S:term:max sz:num Wr:term:max : tactic => `(tactic| (
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hS := $S
  simp only [$H:ident, run_bind, hS, check_range_run 2 8 $sz (by decide) (by decide),
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq]
  simp only [show Int.toNat $sz = $sz from rfl, hrd _ (seg_ok _)]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcL',
    check_instruction_length_ok (L + n) hLn hc0 hcL', is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind]
  have hx : (x).toNat < 2 ^ 512 :=
    Nat.lt_of_lt_of_le (x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  have e5 : (Sail.BitVec.zeroExtend x 512 == 0#512) = (x == 0) := by
    simp only [Sail.BitVec.zeroExtend]
    cases hz : (x == 0) <;> simp_all <;> bv_omega
  have e4 : BitVec.toNatInt (Sail.BitVec.zeroExtend x 512) = (((x).toNat : Nat) : Int) := by
    rw [BitVec.toNatInt, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
    rfl
  simp only [e4, e5, logcount_int_ofNat, bits_of_int_natCast, $Wr:term, run_pure]
  have hm : Mk_rflagsbits 0x00000000#32 = 0#32 := rfl
  have hf' := gprSet_rflags σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
  simp only [hm]
  rw [write_user_rflags_run (σ := { σ with regs := gprSet _ _ _ }) _ ((hf' _).trans hf)]
  simp only []
  rw [write_iptr_run hcL' (by rw [get?_insert_ne (by decide), gprSet_log]; exact hlog),
    popcntFlags_eq]))

set_option hygiene false in
/-- `bc_bsr_exec` with the operand read `hrd` (nonzero source `hz`). -/
local macro "bcm_bsr_exec" H:ident S:term:max sz:num Wr:term:max : tactic => `(tactic| (
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hS := $S
  simp only [$H:ident, run_bind, hS, 
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq]
  simp only [show Int.toNat $sz = $sz from rfl, hrd _ (seg_ok _)]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcL',
    check_instruction_length_ok (L + n) hLn hc0 hcL', is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind]
  have hx : (x).toNat < 2 ^ 512 :=
    Nat.lt_of_lt_of_le (x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  have e5 : (Sail.BitVec.zeroExtend x 512 == 0#512) = (x == 0) := by
    simp only [Sail.BitVec.zeroExtend]
    cases hz : (x == 0) <;> simp_all <;> bv_omega
  have e4 : BitVec.toNatInt (Sail.BitVec.zeroExtend x 512) = (((x).toNat : Nat) : Int) := by
    rw [BitVec.toNatInt, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
    rfl
  have hpos : 0 < (x).toNat := by
    rcases Nat.eq_zero_or_pos (x).toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hz
    · exact h0
  have hlt : (x).toNat < 2 ^ 1024 :=
    Nat.lt_of_lt_of_le (x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  simp only [e4, e5, show (x == 0) = false by simpa using hz, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, run_bind, bsr_eq _ hpos hlt, run_pure, bits_of_int_natCast, $Wr:term]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, gprSet_rflags, hf]
  rw [write_iptr_run hcL' (by rw [get?_insert_ne (by decide), gprSet_log]; exact hlog)]
  simp only [ite_bits]
  exact ⟨_, _, _, _, _, _, rfl⟩))

set_option hygiene false in
/-- `bc_bsr0_exec` with the operand read `hrd` (zero source `hz`). -/
local macro "bcm_bsr0_exec" H:ident S:term:max sz:num : tactic => `(tactic| (
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hS := $S
  simp only [$H:ident, run_bind, hS, 
    select_segment_register_pf hseg hadr, hadr, BitVec.reduceBEq]
  simp only [show Int.toNat $sz = $sz from rfl, hrd _ (seg_ok _)]
  simp only [en, add_to_iptr_off σ pc L n hcL (by omega) hcL',
    check_instruction_length_ok (L + n) hLn hc0 hcL', is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind]
  have hx : (x).toNat < 2 ^ 512 :=
    Nat.lt_of_lt_of_le (x).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  have e5 : (Sail.BitVec.zeroExtend x 512 == 0#512) = (x == 0) := by
    simp only [Sail.BitVec.zeroExtend]
    cases hz : (x == 0) <;> simp_all <;> bv_omega
  simp only [e5, show (x == 0) = true by simpa using hz, ↓reduceIte, run_bind]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same, hf]
  rw [write_iptr_run hcL' (by rw [get?_insert_ne (by decide)]; exact hlog)]
  simp only [ite_bits]
  exact ⟨_, _, _, _, _, _, rfl⟩))

/-- `tzcnt` (64-bit) on any source operand `hrd`. -/
theorem tzcnt_m64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_tzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBC#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (BitVec.ofNat 64 (tzFrom x.toNat 64 0))
        (zcFlags f (bool_to_bits (tzFrom x.toNat 64 0 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_zc_exec x86_tzcnt (select_operand_size_rexw hw) 8 tzcnt_eq (write_rgfi_size8_run _ _ _ hlog)

/-- `lzcnt` (64-bit) on any source operand `hrd`. -/
theorem lzcnt_m64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_lzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (BitVec.ofNat 64 (lzFrom x.toNat 64 64))
        (zcFlags f (bool_to_bits (lzFrom x.toNat 64 64 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_zc_exec x86_lzcnt (select_operand_size_rexw hw) 8 lzcnt_eq (write_rgfi_size8_run _ _ _ hlog)

/-- `popcnt` (64-bit) on any source operand `hrd`. -/
theorem popcnt_m64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (BitVec.ofNat 64 (bitCount x.toNat))
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (x == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 (L + n)) σ.choiceState) := by
  bcm_pop_exec x86_popcnt (select_operand_size_rexw hw) 8 (write_rgfi_size8_run _ _ _ hlog)

/-- `bsr` (64-bit) on a nonzero source operand `hrd`. -/
theorem bsr_m64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x ≠ 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (BitVec.ofNat 64 (Nat.log2 x.toNat))
        (zcFlags f 0#1 c p ac s o) (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_bsr_exec x86_bsr (select_operand_size_rexw hw) 8 (write_rgfi_size8_run _ _ _ hlog)

/-- `bsr` (64-bit) on a zero source operand `hrd`: no register write. -/
theorem bsr0_m64_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip
          (pc + BitVec.ofNat 64 (L + n))
        choiceState := cs } := by
  bcm_bsr0_exec x86_bsr (select_operand_size_rexw hw) 8

/-- `tzcnt` (32-bit) on any source operand `hrd`. -/
theorem tzcnt_m32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_tzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBC#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (((BitVec.ofNat 64 (tzFrom x.toNat 32 0)).setWidth 32).setWidth 64)
        (zcFlags f (bool_to_bits (tzFrom x.toNat 32 0 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_zc_exec x86_tzcnt (select_operand_size_norexw hw hopr) 4 tzcnt_eq (write_rgfi_size4_run _ _
      _ hlog)

/-- `lzcnt` (32-bit) on any source operand `hrd`. -/
theorem lzcnt_m32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_lzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (((BitVec.ofNat 64 (lzFrom x.toNat 32 32)).setWidth 32).setWidth 64)
        (zcFlags f (bool_to_bits (lzFrom x.toNat 32 32 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_zc_exec x86_lzcnt (select_operand_size_norexw hw hopr) 4 lzcnt_eq (write_rgfi_size4_run _ _
      _ hlog)

/-- `popcnt` (32-bit) on any source operand `hrd`. -/
theorem popcnt_m32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (((BitVec.ofNat 64 (bitCount x.toNat)).setWidth 32).setWidth 64)
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (x == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 (L + n)) σ.choiceState) := by
  bcm_pop_exec x86_popcnt (select_operand_size_norexw hw hopr) 4 (write_rgfi_size4_run _ _ _ hlog)

/-- `bsr` (32-bit) on a nonzero source operand `hrd`. -/
theorem bsr_m32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x ≠ 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (((BitVec.ofNat 64 (Nat.log2 x.toNat)).setWidth 32).setWidth 64)
        (zcFlags f 0#1 c p ac s o) (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_bsr_exec x86_bsr (select_operand_size_norexw hw hopr) 4 (write_rgfi_size4_run _ _ _ hlog)

/-- `bsr` (32-bit) on a zero source operand `hrd`: no register write. -/
theorem bsr0_m32_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip
          (pc + BitVec.ofNat 64 (L + n))
        choiceState := cs } := by
  bcm_bsr0_exec x86_bsr (select_operand_size_norexw hw hopr) 4

/-- `tzcnt` (16-bit) on any source operand `hrd`. -/
theorem tzcnt_m16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64} {old : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_tzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBC#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (Narrow.mergeLow16 old ((BitVec.ofNat 64 (tzFrom x.toNat 16 0)).setWidth 16))
        (zcFlags f (bool_to_bits (tzFrom x.toNat 16 0 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_zc_exec x86_tzcnt (Rot816.select_operand_size_66 hw hopr) 2 tzcnt_eq
      (Narrow.write_rgfi_size2_run _ _ _ hlog hold)

/-- `lzcnt` (16-bit) on any source operand `hrd`. -/
theorem lzcnt_m16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64} {old : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_lzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (Narrow.mergeLow16 old ((BitVec.ofNat 64 (lzFrom x.toNat 16 16)).setWidth 16))
        (zcFlags f (bool_to_bits (lzFrom x.toNat 16 16 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_zc_exec x86_lzcnt (Rot816.select_operand_size_66 hw hopr) 2 lzcnt_eq
      (Narrow.write_rgfi_size2_run _ _ _ hlog hold)

/-- `popcnt` (16-bit) on any source operand `hrd`. -/
theorem popcnt_m16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64} {old : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (Narrow.mergeLow16 old ((BitVec.ofNat 64 (bitCount x.toNat)).setWidth 16))
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (x == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 (L + n)) σ.choiceState) := by
  bcm_pop_exec x86_popcnt (Rot816.select_operand_size_66 hw hopr) 2 (Narrow.write_rgfi_size2_run _
      _ _ hlog hold)

/-- `bsr` (16-bit) on a nonzero source operand `hrd`. -/
theorem bsr_m16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64} {old : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old) (hz
        : x ≠ 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (Narrow.mergeLow16 old ((BitVec.ofNat 64 (Nat.log2 x.toNat)).setWidth 16))
        (zcFlags f 0#1 c p ac s o) (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm_bsr_exec x86_bsr (Rot816.select_operand_size_66 hw hopr) 2 (Narrow.write_rgfi_size2_run _ _
      _ hlog hold)

/-- `bsr` (16-bit) on a zero source operand `hrd`: no register write. -/
theorem bsr0_m16_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip
          (pc + BitVec.ofNat 64 (L + n))
        choiceState := cs } := by
  bcm_bsr0_exec x86_bsr (Rot816.select_operand_size_66 hw hopr) 2

end KrakenRefinement.Model.BitCount
