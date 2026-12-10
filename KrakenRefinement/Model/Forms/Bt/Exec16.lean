import KrakenRefinement.Model.Forms.Bts.Exec16

/-!
# Stage T3, model side: `bt` on a 16-bit register base

The handlers `x86_bt_0f_a3` and `x86_bt_bts_btr_btc_0f_ba` (`/4`) at operand size 2 (a `66`
prefix, no REX.W), for any prefix vector `pf` with the operand-size override and no segment or
address-size prefix: CF := bit `j` of the low word of the base (`j` the offset modulo 16), ZF
kept, PF AF SF OF drawn, no register written (`btPost`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Bt
open KrakenRefinement.Model.Bts KrakenRefinement.Model.Rot816

namespace KrakenRefinement.Model.Bt

variable [SailChoice]

/-- `66 0F A3 /r` on a 16-bit register (mod = 11), after the two-byte decode. -/
theorem bt16_a3_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b o : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b)
    (hoff : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg modrm) rex 2#2)) = some o) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_0f_a3 .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xA3#8 modrm sib).run σ = .ok ()
      (btPost σ f (bool_to_bits (b.getLsbD ((o.setWidth 16).toNat % 16))) p a s o'
        (pc + BitVec.ofNat 64 L) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  simp only [x86_bt_0f_a3, run_bind, NarrowMem.select_segment_register_pf hseg hadr,
    alignment_checking_enabled_p_run h, select_operand_size_66 hw hopr, NarrowMem.rgfi_size2_run,
    hoff, hmod, BitVec.reduceBEq, ↓reduceIte, run_pure, e2]
  have hcL := hc L (Nat.le_refl _)
  have hj : (o.setWidth 16).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hm : mod (BitVec.toNatInt ((o.setWidth 16).setWidth 64)) (ash_left_int 2 3) =
      (((o.setWidth 16).toNat % 16 : Nat) : Int) := by
    rw [show ash_left_int 2 3 = ((16 : Nat) : Int) from rfl, BitVec.toNatInt,
      show Int.ofNat ((o.setWidth 16).setWidth 64).toNat =
        (((o.setWidth 16).toNat : Nat) : Int) by simp; omega, mod_natCast _ _ (by decide)]
  have hcf : logbit_bits (((o.setWidth 16).toNat % 16 : Nat) : Int)
      (Sail.BitVec.zeroExtend ((b.setWidth 16).setWidth 64) 256) =
      bool_to_bits (b.getLsbD ((o.setWidth 16).toNat % 16)) := logbit_zext16 b _ hj 256 (by decide)
  simp only [add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    check_instruction_length_ok L hL (canonical_of_offsets hc) hcL, is_some, Bool.false_eq_true,
    ↓reduceIte, run_bind, NarrowMem.rgfi_size2_run, hbase, run_pure, hm, hcf]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcL (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

/-- `66 0F BA /4 ib` on a 16-bit register (mod = 11), after the two-byte decode (`L` bytes up
to and including the ModRM byte; the imm8 at `pc + L`). -/
theorem bt16_ba_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    (hopr : _get_prefixes_opr pf = 0x66#8) {rex modrm sib ib : BitVec 8}
    (hw : logbitp_bits 3 rex = false) (hmod : _get_modr_m_mod modrm = 3#2)
    (hreg : _get_modr_m_reg modrm = 4#3) (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) {b : BitVec 64}
    (hbase : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some b) :
    ∃ (p a s o' : BitVec 1) (cs : SailChoice.src.α),
    (x86_bt_bts_btr_btc_0f_ba .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48)
        pf rex 0xBA#8 modrm sib).run σ = .ok ()
      (btPost σ f (bool_to_bits (b.getLsbD (ib.toNat % 16))) p a s o'
        (pc + BitVec.ofNat 64 (L + 1)) cs) := by
  have hlog := h.log_register_writes
  have e2 : Sail.BitVec.zeroExtend (bits_of_int 0 3) 48 = BitVec.ofNat 48 0 := by decide
  have hcL := hc L (by omega)
  have hcL1 := hc (L + 1) (Nat.le_refl _)
  simp only [x86_bt_bts_btr_btc_0f_ba, run_bind, NarrowMem.select_segment_register_pf hseg hadr,
    select_operand_size_66 hw hopr, hmod, BitVec.reduceBEq]
  simp +decide only [operand_rm_reg2_run (Int.toNat 2) rfl _ _ _ _ _ _ _ _ _ hbase]
  simp only [e2, add_to_iptr_off σ pc L 0 hcL (by decide) hcL, Nat.add_zero,
    rme08_fetch_run h hrip _ hib]
  have hlh : loghead_int (1 + 3) (BitVec.toNatInt ib) = ((ib.toNat % 16 : Nat) : Int) := by
    simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
    simp
  have hj : ib.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hcf : logbit_bits ((((ib.toNat % 16 : Nat) : Int).toNat : Nat) : Int)
      (Sail.BitVec.zeroExtend ((b.setWidth 16).setWidth 64) 512) =
      bool_to_bits (b.getLsbD (ib.toNat % 16)) := by
    rw [Int.toNat_natCast]
    exact logbit_zext16 b _ hj 512 (by decide)
  simp only [add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL (canonical_of_offsets hc) hcL1, is_some,
    Bool.false_eq_true, ↓reduceIte, run_bind, hlh,
    check_range_run 0 64 ((ib.toNat % 16 : Nat) : Int) (by omega) (by omega), run_pure, hcf, hreg,
    BitVec.reduceBEq, Bool.or_false]
  rw [readReg_run' .rflags]
  simp only [hf]
  simp +decide only [readReg_run' .rflags, writeReg_run, AluReg.undef_flg_run,
    Std.ExtDHashMap.get?_insert_self, insert_insert_same]
  rw [write_iptr_run hcL1 (by rw [get?_insert_ne (by decide)]; exact hlog)]
  exact ⟨_, _, _, _, _, rfl⟩

end KrakenRefinement.Model.Bt
