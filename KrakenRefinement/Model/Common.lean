import KrakenRefinement.Model.Decode
import KrakenRefinement.Model.Regs

/-!
# Pieces shared by the instruction semantics of the pilot forms

64-bit operand size under REX.W, 64-bit GPR read/write by index, the default segment, the
instruction-length check, `write_iptr`, and `write_user_rflags` with no undefined flags.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

/-- The rflags value after `write_user_rflags u 0`: CF PF AF ZF SF OF taken from `u`. -/
def rflagsMerge (f u : BitVec 32) : BitVec 32 :=
  _update_rflagsbits_of
    (_update_rflagsbits_sf
      (_update_rflagsbits_zf
        (_update_rflagsbits_af
          (_update_rflagsbits_pf (_update_rflagsbits_cf f (_get_rflagsbits_cf u))
            (_get_rflagsbits_pf u)) (_get_rflagsbits_af u)) (_get_rflagsbits_zf u))
      (_get_rflagsbits_sf u)) (_get_rflagsbits_of u)

/-- REX.W is bit 3 of a REX byte 0x48..0x4F. -/
theorem rexw_facts (b : BitVec 8) (h1 : 0x48 ≤ b.toNat) (h2 : b.toNat ≤ 0x4F) :
    logbitp_bits 3 b = true := by
  have : b = 0x48#8 ∨ b = 0x49#8 ∨ b = 0x4A#8 ∨ b = 0x4B#8 ∨ b = 0x4C#8 ∨ b = 0x4D#8 ∨
      b = 0x4E#8 ∨ b = 0x4F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem check_instruction_length_ok {pc : BitVec 64} (k : Nat) (hk15 : k ≤ 15)
    (hpc : Canonical pc) (hk : Canonical (pc + BitVec.ofNat 64 k)) :
    check_instruction_length (pc.setWidth 48) ((pc + BitVec.ofNat 64 k).setWidth 48) 0#3 = none := by
  have hsum : (pc + BitVec.ofNat 64 k).toInt = pc.toInt + k := by
    have := (canonical_iff pc).1 hpc
    rw [BitVec.toInt_add, BitVec.toInt_eq_toNat_bmod (BitVec.ofNat 64 k), BitVec.toNat_ofNat]
    simp only [Int.bmod]; split <;> split <;> omega
  have h1 := (canonical_iff pc).1 hpc
  have h2 := (canonical_iff _).1 hk
  simp only [check_instruction_length, toInt_setWidth48_of_canonical hpc,
    toInt_setWidth48_of_canonical hk, hsum, bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toNatInt]
  have e0 : Int.ofNat (BitVec.ofInt 3 ↑(Int.ofNat (0#3).toNat).toNat).toNat = 0 := by decide
  rw [hsum] at h2
  rw [e0, Int.add_zero, Int.bmod_eq_of_le (n := pc.toInt + k) (m := 2 ^ 48) (by omega) (by omega),
    Int.bmod_eq_of_le (n := pc.toInt) (m := 2 ^ 48) (by omega) (by omega),
    Int.bmod_eq_of_le (n := pc.toInt + k) (m := 2 ^ 49) (by omega) (by omega),
    show pc.toInt + (k : Int) - pc.toInt = k by omega,
    Int.bmod_eq_of_le (n := k) (m := 2 ^ 50) (by omega) (by omega)]
  simp only [decide_eq_true_eq]; split <;> first | rfl | omega

theorem check_instruction_length_ok' {pc : BitVec 64} (k : Nat) (d : BitVec 3) (hk15 : k + d.toNat ≤ 15)
    (hpc : Canonical pc) (hk : Canonical (pc + BitVec.ofNat 64 (k + d.toNat))) :
    check_instruction_length (pc.setWidth 48) ((pc + BitVec.ofNat 64 k).setWidth 48) d = none := by
  have h1 := (canonical_iff pc).1 hpc
  have hsum' : ∀ j ≤ 15, (pc + BitVec.ofNat 64 j).toInt = pc.toInt + j := by
    intro j hj
    rw [BitVec.toInt_add, BitVec.toInt_eq_toNat_bmod (BitVec.ofNat 64 j), BitVec.toNat_ofNat]
    simp only [Int.bmod]; split <;> split <;> omega
  have h2 := (canonical_iff _).1 hk
  rw [hsum' _ hk15] at h2
  have hkc : Canonical (pc + BitVec.ofNat 64 k) := by
    rw [canonical_iff, hsum' k (by omega)]; omega
  have hd := d.isLt
  simp only [check_instruction_length, toInt_setWidth48_of_canonical hpc,
    toInt_setWidth48_of_canonical hkc, hsum' k (by omega), bits_of_int_eq, BitVec.toInt_ofInt, BitVec.toNatInt]
  have e0 : Int.ofNat (BitVec.ofInt 3 ↑(Int.ofNat d.toNat).toNat).toNat = d.toNat := by
    simp
  rw [e0, Int.bmod_eq_of_le (n := pc.toInt + k) (m := 2 ^ 48) (by omega) (by omega),
    Int.bmod_eq_of_le (n := pc.toInt) (m := 2 ^ 48) (by omega) (by omega),
    Int.bmod_eq_of_le (n := pc.toInt + k + d.toNat) (m := 2 ^ 49) (by omega) (by omega),
    show pc.toInt + (k : Int) + d.toNat - pc.toInt = (k + d.toNat : Nat) by omega,
    Int.bmod_eq_of_le (n := ((k + d.toNat : Nat) : Int)) (m := 2 ^ 50) (by omega) (by omega)]
  simp only [decide_eq_true_eq]; split <;> first | rfl | omega

variable [SailChoice]

theorem write_rip_run (v : BitVec 48) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rip v).run σ = .ok () { σ with regs := σ.regs.insert .rip (Sail.BitVec.signExtend v 64) } := by
  simp only [write_rip, run_bind, writeReg_run, regval_into_reg]
  erw [readReg_run (r := .log_register_writes) (by rw [get?_insert_ne (by decide)]; exact hlog)]
  rfl

theorem write_iptr_run {x : BitVec 64} (hx : Canonical x) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_iptr .Mode_64bit (x.setWidth 48)).run σ = .ok () { σ with regs := σ.regs.insert .rip x } := by
  simp only [write_iptr, in_64bit_mode, ↓reduceIte, write_rip_run _ hlog]
  rw [show Sail.BitVec.signExtend (x.setWidth 48) 64 = x from hx]

theorem select_operand_size_rexw {rex : BitVec 8} (hw : logbitp_bits 3 rex = true) (pf : BitVec 52)
    (σ : XState) :
    (select_operand_size .Mode_64bit false rex false pf false false false).run σ = .ok 8 σ := by
  simp [select_operand_size, in_64bit_mode, hw]

theorem rgfi_size8_run (i : BitVec 4) (rex : BitVec 8) (σ : XState) :
    (rgfi_size (bits_of_int 8 4) i rex).run σ =
      match gprGet? σ.regs (regOfIdx i) with
      | some v => .ok v σ
      | none => .error .Unreachable σ := by
  simp +decide only [rgfi_size, show bits_of_int 8 4 = 8#4 by decide, eq_bits_nat, rr64,
    Bool.false_eq_true, ↓reduceIte]
  exact rgfi_run i σ

theorem write_rgfi_size8_run (i : BitVec 4) (v : BitVec 64) (rex : BitVec 8) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rgfi_size (bits_of_int 8 4) i v rex).run σ =
      .ok () { σ with regs := gprSet σ.regs (regOfIdx i) v } := by
  simp +decide only [write_rgfi_size, show bits_of_int 8 4 = 8#4 by decide, eq_bits_nat, wr64,
    Bool.false_eq_true, ↓reduceIte]
  exact write_rgfi_run i v hlog

theorem write_user_rflags_run (u : BitVec 32) {σ : XState} {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    (write_user_rflags u 0#32).run σ =
      .ok () { σ with regs := σ.regs.insert .rflags (rflagsMerge f u) } := by
  simp +decide only [write_user_rflags, run_bind, readReg_run' .rflags, writeReg_run, hf,
    Std.ExtDHashMap.get?_insert_self, Bool.false_eq_true, ↓reduceIte, insert_insert_same]
  rfl

theorem select_segment_register_pfOf (op : BitVec 8) (n : BitVec 4) (md : BitVec 2) (rm : BitVec 3)
    (sib : BitVec 8) (σ : XState) :
    (select_segment_register .Mode_64bit (pfOf op n) md rm sib).run σ =
      .ok (if ((md == 1#2 || md == 2#2) && rm == 5#3 ||
          (!md == 3#2 && (rm == 4#3 && _get_sib_base sib == 4#3) ||
            (md == 1#2 || md == 2#2) && (rm == 4#3 && _get_sib_base sib == 5#3))) = true
        then 2 else 3) σ := by
  simp only [select_segment_register, pfOf_seg, select_address_size, pfOf_adr, in_64bit_mode,
    eq_bits_nat]
  simp +decide only [↓reduceIte, run_bind,
    run_pure]
  split <;> rfl

theorem operand_rm_reg8_run (sz8 : Nat) (hs : sz8 = 8) (ac mp : Bool) (seg : Nat) (p4 : Bool)
    (rip : BitVec 48) (rex : BitVec 8) (rm : BitVec 3) (sib : BitVec 8) (k : BitVec 3) {σ : XState}
    {a : BitVec 64} (ha : gprGet? σ.regs (regOfIdx (reg_index rm rex 0#2)) = some a) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 sz8 ac mp seg p4 rip rex rm 3#2 sib k).run σ =
      .ok (Sail.BitVec.zeroExtend a 512, 0, 0#64) σ := by
  subst hs
  simp only [x86_operand_from_modr_m_and_sib_bytes, BitVec.reduceBEq, ↓reduceIte, run_bind,
    run_pure, show ((8 : Nat) : Int) = 8 from rfl, rgfi_size8_run, ha]

end KrakenRefinement.Model
