import KrakenRefinement.Model.Forms.BitCount.Exec
import KrakenRefinement.Model.Lib.Addr32

/-!
# Stage T5 (pass 3, model side): `tzcnt`, `lzcnt`, `popcnt`, `bsr` with a memory source at
address size 32

**Prefix scan.** Kraken emits `67` first, then the operand-size prefix and the mandatory prefix
(`67 [66] [F3] [REX] 0F op`). `pfAF3`, `pfA66F3` are the model's prefix vectors after `67 F3` and
`67 66 F3` (`pfA`, `pfA66` of `Model/Lib/Addr32.lean` cover `67` and `67 66`), with their fields;
`pre67_F3_run`, `pre67_F3_rex_run`, `pre67_66_F3_run`, `pre67_66_F3_rex_run` are the scans.

**Runs.** The `_67` twins of the memory-source runs of `Model/Forms/BitCount/Exec.lean`
(`tzcnt_m64_exec_run` … `bsr0_m16_exec_run`) for a prefix vector with `adr = 67`: the handler's
`p4` is then `true`, so the operand read `hrd` is taken at `p4 = true`, and the segment register
comes from `select_segment_register_pf67`. Statements and proofs are the address-size-64 ones with
these substitutions (`test/hw/t5/tools/bc67.py`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Sse
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32

namespace KrakenRefinement.Model.BitCount

-- The 64-bit lemmas carry `hopr` only so that both widths have one hypothesis list.
set_option linter.unusedVariables false

/-! ## Prefix scan -/

/-- The prefix vector after `67 F3 [REX] op`: `adr = 67`, `rep = F3`. -/
def pfAF3 (op : BitVec 8) (n : BitVec 4) : BitVec 52 :=
  _update_prefixes_num (_update_prefixes_nxt
    (_update_prefixes_rep (_update_prefixes_adr 0#52 0x67#8) 0xF3#8) op) n

/-- The prefix vector after `67 66 F3 [REX] op`: `adr = 67`, `opr = 66`, `rep = F3`. -/
def pfA66F3 (op : BitVec 8) (n : BitVec 4) : BitVec 52 :=
  _update_prefixes_num (_update_prefixes_nxt (_update_prefixes_rep
    (_update_prefixes_opr (_update_prefixes_adr 0#52 0x67#8) 0x66#8) 0xF3#8) op) n

macro "pfAF3_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [pfAF3, pfA66F3, _get_prefixes_lck, _get_prefixes_num, _get_prefixes_nxt,
    _get_prefixes_adr, _get_prefixes_seg, _get_prefixes_opr, _get_prefixes_rep,
    _update_prefixes_num, _update_prefixes_nxt, _update_prefixes_opr, _update_prefixes_rep,
    _update_prefixes_adr, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    Sail.BitVec.extractLsb]
  try (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega)))

theorem pfAF3_lck (op n) : _get_prefixes_lck (pfAF3 op n) = 0 := by pfAF3_field
theorem pfAF3_num (op n) : _get_prefixes_num (pfAF3 op n) = n := by pfAF3_field
theorem pfAF3_nxt (op n) : _get_prefixes_nxt (pfAF3 op n) = op := by pfAF3_field
theorem pfAF3_adr (op n) : _get_prefixes_adr (pfAF3 op n) = 0x67#8 := by pfAF3_field
theorem pfAF3_seg (op n) : _get_prefixes_seg (pfAF3 op n) = 0 := by pfAF3_field
theorem pfAF3_opr (op n) : _get_prefixes_opr (pfAF3 op n) = 0 := by pfAF3_field
theorem pfAF3_rep (op n) : _get_prefixes_rep (pfAF3 op n) = 0xF3#8 := by pfAF3_field

theorem pfA66F3_lck (op n) : _get_prefixes_lck (pfA66F3 op n) = 0 := by pfAF3_field
theorem pfA66F3_num (op n) : _get_prefixes_num (pfA66F3 op n) = n := by pfAF3_field
theorem pfA66F3_nxt (op n) : _get_prefixes_nxt (pfA66F3 op n) = op := by pfAF3_field
theorem pfA66F3_adr (op n) : _get_prefixes_adr (pfA66F3 op n) = 0x67#8 := by pfAF3_field
theorem pfA66F3_seg (op n) : _get_prefixes_seg (pfA66F3 op n) = 0 := by pfAF3_field
theorem pfA66F3_opr (op n) : _get_prefixes_opr (pfA66F3 op n) = 0x66#8 := by pfAF3_field
theorem pfA66F3_rep (op n) : _get_prefixes_rep (pfA66F3 op n) = 0xF3#8 := by pfAF3_field

variable [SailChoice]

theorem pre67_F3_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xF3#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfAF3 op 2#4, 0#8) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [get_prefixes, get_prefixes_67_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    Sse.get_prefixes_F3_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb2 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre67_F3_rex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0xF3#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some rex)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfAF3 op 3#4, rex) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  have hc3 := hc 3 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [show pc + BitVec.ofNat 64 3 = pc + 1#64 + 1#64 + 1#64 by bv_omega] at hc3 hb3
  rw [get_prefixes, get_prefixes_67_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    Sse.get_prefixes_F3_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    get_prefixes_rex_run h hrip hc2 hc3 hb2 hr1 hr2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb3 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre67_66_F3_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x66#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some 0xF3#8)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfA66F3 op 3#4, 0#8) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  have hc3 := hc 3 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [show pc + BitVec.ofNat 64 3 = pc + 1#64 + 1#64 + 1#64 by bv_omega] at hc3 hb3
  rw [get_prefixes, get_prefixes_67_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    NopAlign.get_prefixes_66_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    Sse.get_prefixes_F3_run h hrip hc2 hc3 hb2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb3 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre67_66_F3_rex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x66#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some 0xF3#8)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some rex)
    (hb4 : σ.mem[memKey (pc + BitVec.ofNat 64 4)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfA66F3 op 4#4, rex) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  have hc3 := hc 3 (by omega)
  have hc4 := hc 4 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [show pc + BitVec.ofNat 64 3 = pc + 1#64 + 1#64 + 1#64 by bv_omega] at hc3 hb3
  rw [show pc + BitVec.ofNat 64 4 = pc + 1#64 + 1#64 + 1#64 + 1#64 by bv_omega] at hc4 hb4
  rw [get_prefixes, get_prefixes_67_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    NopAlign.get_prefixes_66_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    Sse.get_prefixes_F3_run h hrip hc2 hc3 hb2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_rex_run h hrip hc3 hc4 hb3 hr1 hr2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb4 hcode hnrex _ (by decide) _ (by decide)]
  rfl

/-! ## The runs at address size 32 -/

set_option hygiene false in
/-- `bc_zc_exec` with the operand read `hrd`. -/
local macro "bcm67_zc_exec" H:ident S:term:max sz:num E:ident Wr:term:max : tactic => `(tactic| (
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hS := $S
  simp only [$H:ident, run_bind, hS, check_range_run 2 8 $sz (by decide) (by decide),
    select_segment_register_pf67 hseg hadr, hadr, BitVec.reduceBEq]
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
local macro "bcm67_pop_exec" H:ident S:term:max sz:num Wr:term:max : tactic => `(tactic| (
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hS := $S
  simp only [$H:ident, run_bind, hS, check_range_run 2 8 $sz (by decide) (by decide),
    select_segment_register_pf67 hseg hadr, hadr, BitVec.reduceBEq]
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
local macro "bcm67_bsr_exec" H:ident S:term:max sz:num Wr:term:max : tactic => `(tactic| (
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hS := $S
  simp only [$H:ident, run_bind, hS, 
    select_segment_register_pf67 hseg hadr, hadr, BitVec.reduceBEq]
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
local macro "bcm67_bsr0_exec" H:ident S:term:max sz:num : tactic => `(tactic| (
  have hlog := h.log_register_writes
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL := hc L (by omega)
  have hcL' := hc (L + n) (Nat.le_refl _)
  have en := zeroExtend_bits_of_int_3 (show n < 8 by omega)
  have hS := $S
  simp only [$H:ident, run_bind, hS, 
    select_segment_register_pf67 hseg hadr, hadr, BitVec.reduceBEq]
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
theorem tzcnt_m64_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_tzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBC#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (BitVec.ofNat 64 (tzFrom x.toNat 64 0))
        (zcFlags f (bool_to_bits (tzFrom x.toNat 64 0 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm67_zc_exec x86_tzcnt (select_operand_size_rexw hw) 8 tzcnt_eq (write_rgfi_size8_run _ _ _ hlog)

/-- `lzcnt` (64-bit) on any source operand `hrd`. -/
theorem lzcnt_m64_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_lzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (BitVec.ofNat 64 (lzFrom x.toNat 64 64))
        (zcFlags f (bool_to_bits (lzFrom x.toNat 64 64 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm67_zc_exec x86_lzcnt (select_operand_size_rexw hw) 8 lzcnt_eq (write_rgfi_size8_run _ _ _ hlog)

/-- `popcnt` (64-bit) on any source operand `hrd`. -/
theorem popcnt_m64_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (BitVec.ofNat 64 (bitCount x.toNat))
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (x == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 (L + n)) σ.choiceState) := by
  bcm67_pop_exec x86_popcnt (select_operand_size_rexw hw) 8 (write_rgfi_size8_run _ _ _ hlog)

/-- `bsr` (64-bit) on a nonzero source operand `hrd`. -/
theorem bsr_m64_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x ≠ 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (BitVec.ofNat 64 (Nat.log2 x.toNat))
        (zcFlags f 0#1 c p ac s o) (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm67_bsr_exec x86_bsr (select_operand_size_rexw hw) 8 (write_rgfi_size8_run _ _ _ hlog)

/-- `bsr` (64-bit) on a zero source operand `hrd`: no register write. -/
theorem bsr0_m64_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = true)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip
          (pc + BitVec.ofNat 64 (L + n))
        choiceState := cs } := by
  bcm67_bsr0_exec x86_bsr (select_operand_size_rexw hw) 8

/-- `tzcnt` (32-bit) on any source operand `hrd`. -/
theorem tzcnt_m32_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_tzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBC#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (((BitVec.ofNat 64 (tzFrom x.toNat 32 0)).setWidth 32).setWidth 64)
        (zcFlags f (bool_to_bits (tzFrom x.toNat 32 0 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm67_zc_exec x86_tzcnt (select_operand_size_norexw hw hopr) 4 tzcnt_eq (write_rgfi_size4_run _ _
      _ hlog)

/-- `lzcnt` (32-bit) on any source operand `hrd`. -/
theorem lzcnt_m32_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    ∃ (p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_lzcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (((BitVec.ofNat 64 (lzFrom x.toNat 32 32)).setWidth 32).setWidth 64)
        (zcFlags f (bool_to_bits (lzFrom x.toNat 32 32 == 0)) (bool_to_bits (x == 0)) p ac s o)
        (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm67_zc_exec x86_lzcnt (select_operand_size_norexw hw hopr) 4 lzcnt_eq (write_rgfi_size4_run _ _
      _ hlog)

/-- `popcnt` (32-bit) on any source operand `hrd`. -/
theorem popcnt_m32_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (((BitVec.ofNat 64 (bitCount x.toNat)).setWidth 32).setWidth 64)
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (x == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 (L + n)) σ.choiceState) := by
  bcm67_pop_exec x86_popcnt (select_operand_size_norexw hw hopr) 4 (write_rgfi_size4_run _ _ _ hlog)

/-- `bsr` (32-bit) on a nonzero source operand `hrd`. -/
theorem bsr_m32_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x ≠ 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (((BitVec.ofNat 64 (Nat.log2 x.toNat)).setWidth 32).setWidth 64)
        (zcFlags f 0#1 c p ac s o) (pc + BitVec.ofNat 64 (L + n)) cs) := by
  bcm67_bsr_exec x86_bsr (select_operand_size_norexw hw hopr) 4 (write_rgfi_size4_run _ _ _ hlog)

/-- `bsr` (32-bit) on a zero source operand `hrd`: no register write. -/
theorem bsr0_m32_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf = 0)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 4 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip
          (pc + BitVec.ofNat 64 (L + n))
        choiceState := cs } := by
  bcm67_bsr0_exec x86_bsr (select_operand_size_norexw hw hopr) 4

/-- `tzcnt` (16-bit) on any source operand `hrd`. -/
theorem tzcnt_m16_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64} {old : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg true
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
  bcm67_zc_exec x86_tzcnt (Rot816.select_operand_size_66 hw hopr) 2 tzcnt_eq
      (Narrow.write_rgfi_size2_run _ _ _ hlog hold)

/-- `lzcnt` (16-bit) on any source operand `hrd`. -/
theorem lzcnt_m16_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64} {old : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg true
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
  bcm67_zc_exec x86_lzcnt (Rot816.select_operand_size_66 hw hopr) 2 lzcnt_eq
      (Narrow.write_rgfi_size2_run _ _ _ hlog hold)

/-- `popcnt` (16-bit) on any source operand `hrd`. -/
theorem popcnt_m16_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64} {old : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ)
    (hold : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some old) :
    (x86_popcnt .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xB8#8 modrm sib).run σ = .ok ()
      (bcPost σ (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2))
        (Narrow.mergeLow16 old ((BitVec.ofNat 64 (bitCount x.toNat)).setWidth 16))
        (updFlags f 0#1 0#1 0#1 (bool_to_bits (x == 0)) 0#1 0#1)
        (pc + BitVec.ofNat 64 (L + n)) σ.choiceState) := by
  bcm67_pop_exec x86_popcnt (Rot816.select_operand_size_66 hw hopr) 2 (Narrow.write_rgfi_size2_run _
      _ _ hlog hold)

/-- `bsr` (16-bit) on a nonzero source operand `hrd`. -/
theorem bsr_m16_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64} {old : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg true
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
  bcm67_bsr_exec x86_bsr (Rot816.select_operand_size_66 hw hopr) 2 (Narrow.write_rgfi_size2_run _ _
      _ hlog hold)

/-- `bsr` (16-bit) on a zero source operand `hrd`: no register write. -/
theorem bsr0_m16_exec_run_67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat)
    (hn : n ≤ 4) (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k))
    {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0) (hadr : _get_prefixes_adr pf = 0x67#8)
    {rex modrm sib : BitVec 8} (hw : logbitp_bits 3 rex = false) (hopr : _get_prefixes_opr pf =
        0x66#8)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {x a : BitVec 64}
    (hrd : ∀ seg : Nat, (seg == 4 || seg == 5) = false →
      (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 2 true false seg true
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        sib 0#3).run σ = .ok (Sail.BitVec.zeroExtend x 512, (n : Int), a) σ) (hz : x = 0) :
    ∃ (c p ac s o : BitVec 1) (cs : SailChoice.src.α),
    (x86_bsr .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBD#8 modrm sib).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (zcFlags f 1#1 c p ac s o)).insert .rip
          (pc + BitVec.ofNat 64 (L + n))
        choiceState := cs } := by
  bcm67_bsr0_exec x86_bsr (Rot816.select_operand_size_66 hw hopr) 2


end KrakenRefinement.Model.BitCount
