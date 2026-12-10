import KrakenRefinement.Model.Forms.Vex.Padd
import KrakenRefinement.Model.Forms.Vex.MoveMem

/-!
# Stage S5 (`MemSrc`), model side: `vpaddd` with a memory second source

`VEX.66.0F FE /r` (`vpaddd`) at VEX.L = 0 (xmm) and 1 (ymm), the first source in VEX.vvvv and the
second a memory operand (mod ≠ 11), after decode, from an effective-address run `hea` (`n`
displacement bytes) and the 16- or 32-byte read `hr` (`w`, no alignment check: `inst_ac? = false`).
`vpaddd_rm_run`: the destination's low 128 or 256 bits are Kraken's `packedBinOp 32 (· + ·)` of
the first source's low bits and the bytes read (`vecAddM`), the bits above are cleared, `rip`
advances past the displacement. The memory twin of `vpaddd_rr_run` (`Model/Forms/Vex/Padd.lean`);
the operand read is `operand_zmm_mem_run` (`Model/Forms/Vex/MoveMem.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Simd
open KrakenRefinement.Model.Vex

namespace KrakenRefinement.Model.MemSrc

variable [SailChoice]

/-- The model state after a packed 32-bit add of the low `B` bits of `zmm[v]` and `m` into
`zmm[d]` (the bits above cleared) and `rip := x`. -/
def vecAddM (σ : XState) (Z : Vector (BitVec 512) 32) (d v : BitVec 4) {B : Nat} (m : BitVec B)
    (x : BitVec 64) : XState :=
  { σ with regs := (σ.regs.insert .zmms (Z.set d.toNat
      (Sail.BitVec.zeroExtend (BitVec.packedBinOp 32 (· + ·) ((Z[v.toNat]'(by omega)).setWidth B)
        m) 512) (by omega))).insert .rip x }

/-- The handler at mod ≠ 11: `zmm[reg] := zmm[vvvv] + w` lane-wise on the low `lBits d.l` bits,
the rest cleared. -/
theorem vpaddd_rm_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat) (hn : n ≤ 4)
    (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) {B : Nat}
    (hB : d.l = 0#1 ∧ B = 128 ∨ d.l = 1#1 ∧ B = 256)
    {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48)
      (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    {w : BitVec 256} (hr : ∀ seg, (seg == 4 || seg == 5) = false →
      (rme_size .Mode_64bit (if d.l = 1#1 then 32 else 16) ea seg ":R" false
        { mem_ptr? := false }).run σ = .ok w σ)
    (hw16 : d.l = 0#1 → w.toNat < 2 ^ 128)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vpaddb_vpaddw_vpaddd_vpaddq_vex .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp 0xFE#8 modrm sib).run σ = .ok ()
      (vecAddM σ Z (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2)
        (vex_vvvv_reg_index .Mode_64bit d.vvvv) (w.setWidth B) (pc + BitVec.ofNat 64 (L + n))) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  generalize hR : reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = iR
  generalize hV : vex_vvvv_reg_index .Mode_64bit d.vvvv = iV
  have c16 : bits_of_int (16 : Int) 7 = 16#7 := rfl
  have c32 : bits_of_int (32 : Int) 7 = 32#7 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  have t32 : Int.toNat 32 = 32 := rfl
  have hrd := fun rt seg hs => operand_zmm_mem_run (n := n) h rt _ seg
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea (hr seg hs)
  rcases hB with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
  all_goals
    simp +decide only [hl, ↓reduceIte] at hr hrd
    simp only [x86_vpaddb_vpaddw_vpaddd_vpaddq_vex, run_bind,
      select_segment_register_pf hseg hadr, rex_byte_from_vex_eq hd, run_pure,
      operand_size_vex hd, hadr, BitVec.reduceBEq, hl, hd.vvvv, hV]
    simp +decide only [↓reduceIte, run_bind, run_pure, hR, c16, c32, t16, t32,
      hrd _ _ (seg_ok _),
      zmmi_size_run hz iV 16#7 128 (.inl ⟨rfl, rfl⟩),
      zmmi_size_run hz iV 32#7 256 (.inr ⟨rfl, rfl⟩),
      e48, hip, check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true]
    try simp only [toNatInt_toNat, truncate_zeroExtend_toNat _ (by decide : 128 ≤ 256),
      truncate_zeroExtend_toNat _ (by decide : 256 ≤ 256),
      zeroExtend_toNat _ 512 (by decide : 256 ≤ 512)]
  case inl =>
    have ew : w.toNat = (w.setWidth 128).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (hw16 hl)]
    rw [show (8 * 16 : Int) = ((128 : Nat) : Int) from rfl, nat_of_int_natCast]
    simp only [run_pure]
    rw [ew, simd_add_spec_packed (B := 128) (k := 4) rfl (by decide)]
    simp only [run_pure, nat_of_int_natCast]
    have hw := write_zmmi_size_run hz iR (BitVec.packedBinOp 32 (· + ·)
      ((Z[iV.toNat]'(by omega)).setWidth 128) (w.setWidth 128)) 16#7 2 128
      (.inl ⟨rfl, rfl, rfl⟩)
    rw [toNatInt_toNat, BitVec.setWidth_eq] at hw
    rw [hw]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcn
      (Sse.log_insert_zmms h _)
  case inr =>
    rw [show (8 * 32 : Int) = ((256 : Nat) : Int) from rfl, nat_of_int_natCast]
    simp only [run_pure]
    rw [simd_add_spec_packed (B := 256) (k := 8) rfl (by decide)]
    simp only [run_pure, nat_of_int_natCast]
    have hw := write_zmmi_size_run hz iR (BitVec.packedBinOp 32 (· + ·)
      ((Z[iV.toNat]'(by omega)).setWidth 256) w) 32#7 3 256
      (.inr ⟨rfl, rfl, rfl⟩)
    rw [toNatInt_toNat, BitVec.setWidth_eq] at hw
    rw [hw, vecAddM, BitVec.setWidth_eq]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcn
      (Sse.log_insert_zmms h _)

end KrakenRefinement.Model.MemSrc
