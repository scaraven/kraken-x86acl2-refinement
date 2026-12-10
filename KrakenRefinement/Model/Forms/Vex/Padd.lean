import KrakenRefinement.Model.Forms.Vex.Move
import KrakenRefinement.Model.Lib.Simd

/-!
# C-3 `vpaddd` between registers, model side

`VEX.66.0F FE /r` (`vpaddd`, pp = 1) at VEX.L = 0 (xmm) and 1 (ymm), with the first source in
VEX.vvvv and a register second source (mod = 11). `dispatch_vpaddd` is the step of `vex_0f_execute`
to the exception check and the handler; `vpaddd_rr_run` is the handler: the destination's low
128 or 256 bits are Kraken's `packedBinOp 32 (· + ·)` of the two sources' low bits
(`Model/Lib/Simd.lean`), the bits above are cleared (register types 2/3).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Simd

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

/-- `vex_0f_execute` on `FE` with pp = 1: the exception check (feature `AVX` at VEX.L = 0, `AVX2`
at VEX.L = 1), then the handler. -/
theorem dispatch_vpaddd (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    (hpp : d.pp = 1#2) :
    vex_0f_execute pm sr tr pf rex vp 0xFE#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-4" [if d.l = 1#1 then ":AVX2" else ":AVX"] pm pf rex
            0xFE#8 modrm sib
          x86_vpaddb_vpaddw_vpaddd_vpaddq_vex pm sr tr pf rex vp 0xFE#8 modrm sib) := by
  rcases l_cases d.l with hl | hl <;>
  simp +decide only [vex_0f_execute, ext_vex_0f_execute, Bool.false_eq_true, ↓reduceIte, hd.pp,
    hd.l, hpp, hl, pure_bind]

omit [SailChoice] in
theorem toNatInt_toNat {n : Nat} (v : BitVec n) : (BitVec.toNatInt v).toNat = v.toNat := rfl

omit [SailChoice] in
theorem zeroExtend_toNat {n : Nat} (v : BitVec n) (m : Nat) (h : n ≤ m) :
    (Sail.BitVec.zeroExtend v m).toNat = v.toNat := by
  simp only [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) h))

omit [SailChoice] in
theorem truncate_zeroExtend_toNat {n : Nat} (v : BitVec n) (h : n ≤ 256) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend v 512) 256).toNat = v.toNat := by
  simp only [Sail.BitVec.truncate, BitVec.toNat_setWidth]
  rw [zeroExtend_toNat _ _ (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) h))

/-- The model state after a packed 32-bit add of the low `B` bits of `zmm[v]` and `zmm[m]` into
`zmm[d]` (the bits above cleared) and `rip := x`. -/
def vecAdd (σ : XState) (Z : Vector (BitVec 512) 32) (d v m : BitVec 4) (B : Nat)
    (x : BitVec 64) : XState :=
  { σ with regs := (σ.regs.insert .zmms (Z.set d.toNat
      (Sail.BitVec.zeroExtend (BitVec.packedBinOp 32 (· + ·) ((Z[v.toNat]'(by omega)).setWidth B)
        ((Z[m.toNat]'(by omega)).setWidth B)) 512) (by omega))).insert .rip x }

/-- The handler at mod = 11: `zmm[reg] := zmm[vvvv] + zmm[rm]` lane-wise on the low
`lBits d.l` bits, the rest cleared. -/
theorem vpaddd_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp)
    {rex modrm sib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vpaddb_vpaddw_vpaddd_vpaddq_vex .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp 0xFE#8 modrm sib).run σ = .ok ()
      (vecAdd σ Z (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2)
        (vex_vvvv_reg_index .Mode_64bit d.vvvv)
        (reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2) (lBits d.l)
        (pc + BitVec.ofNat 64 L)) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hip0 : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 0)).run σ = .ok ((pc + BitVec.ofNat 64 L).setWidth 48) σ :=
    add_to_iptr_off σ pc L 0 hcL (by decide) hcL
  have e0 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  generalize hR : reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = iR
  generalize hM : reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2 = iM
  generalize hV : vex_vvvv_reg_index .Mode_64bit d.vvvv = iV
  have b16 : bits_of_int ((Int.toNat 16 : Nat) : Int) 7 = 16#7 := rfl
  have b32 : bits_of_int ((Int.toNat 32 : Nat) : Int) 7 = 32#7 := rfl
  have c16 : bits_of_int (16 : Int) 7 = 16#7 := rfl
  have c32 : bits_of_int (32 : Int) 7 = 32#7 := rfl
  rcases l_cases d.l with hl | hl
  all_goals
    simp only [x86_vpaddb_vpaddw_vpaddd_vpaddq_vex, run_bind,
      select_segment_register_pf hseg hadr, rex_byte_from_vex_eq hd, run_pure,
      operand_size_vex hd, hadr, BitVec.reduceBEq, hmod, hl, lBits, hd.vvvv, hV]
    simp +decide only [x86_operand_from_modr_m_and_sib_bytes, ↓reduceIte, run_bind, run_pure,
      hM, hR, b16, b32, c16, c32,
      zmmi_size_run hz iM 16#7 128 (.inl ⟨rfl, rfl⟩),
      zmmi_size_run hz iM 32#7 256 (.inr ⟨rfl, rfl⟩),
      zmmi_size_run hz iV 16#7 128 (.inl ⟨rfl, rfl⟩),
      zmmi_size_run hz iV 32#7 256 (.inr ⟨rfl, rfl⟩),
      e0, hip0, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true]
    try simp only [toNatInt_toNat, truncate_zeroExtend_toNat _ (by decide : 128 ≤ 256),
      truncate_zeroExtend_toNat _ (by decide : 256 ≤ 256),
      zeroExtend_toNat _ 512 (by decide : 128 ≤ 512),
      zeroExtend_toNat _ 512 (by decide : 256 ≤ 512)]
  case inl =>
    rw [show (8 * 16 : Int) = ((128 : Nat) : Int) from rfl, nat_of_int_natCast]
    simp only [run_pure]
    rw [simd_add_spec_packed (B := 128) (k := 4) rfl (by decide)]
    simp only [run_pure, nat_of_int_natCast]
    have hw := write_zmmi_size_run hz iR (BitVec.packedBinOp 32 (· + ·)
      ((Z[iV.toNat]'(by omega)).setWidth 128) ((Z[iM.toNat]'(by omega)).setWidth 128)) 16#7 2 128
      (.inl ⟨rfl, rfl, rfl⟩)
    rw [toNatInt_toNat, BitVec.setWidth_eq] at hw
    rw [hw]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL
      (Sse.log_insert_zmms h _)
  case inr =>
    rw [show (8 * 32 : Int) = ((256 : Nat) : Int) from rfl, nat_of_int_natCast]
    simp only [run_pure]
    rw [simd_add_spec_packed (B := 256) (k := 8) rfl (by decide)]
    simp only [run_pure, nat_of_int_natCast]
    have hw := write_zmmi_size_run hz iR (BitVec.packedBinOp 32 (· + ·)
      ((Z[iV.toNat]'(by omega)).setWidth 256) ((Z[iM.toNat]'(by omega)).setWidth 256)) 32#7 3 256
      (.inr ⟨rfl, rfl, rfl⟩)
    rw [toNatInt_toNat, BitVec.setWidth_eq] at hw
    rw [hw]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL
      (Sse.log_insert_zmms h _)

end KrakenRefinement.Model.Vex
