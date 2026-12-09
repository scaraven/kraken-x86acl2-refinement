import KrakenRefinement.Model.Forms.Sse.Move
import KrakenRefinement.Model.Lib.Simd

/-!
# E14 legacy SSE `paddd` and `pshufd` between registers, model side

`paddd` (`66 0F FE /r`) and `pshufd` (`66 0F 70 /r ib`) with a register `rm` operand (mod = 11).
Both handlers read 128 bits of the `rm` register and write the low 128 bits of the `reg`
register (register type 1: bits 128-511 kept), then advance `rip`.

* `paddd`: the model's `simd_add_spec 128 32 dst src` is Kraken's `packedBinOp 32 (· + ·) dst src`
  (`Model/Lib/Simd.lean`, `simd_add_spec_packed` at `k = 4`), with the same operand order as
  Kraken (`Sem:970-973`: `packedBinOp 32 (· + ·) b a`, `b` the destination, `a` the source).
* `pshufd`: the model's `pshufd src imm` (`Out/Pshuf.lean:39`), four `logapp 32` of
  `logtail_int (32 * sel_i) src` with `sel_i` bits `2i`, `2i + 1` of `imm`, is Kraken's
  `src.shuffleDwords imm` (`Sem:228`) as a natural number (`pshufd_eq`). The immediate is the
  byte after the ModRM byte (`rme_size 1` at `rip`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Simd

namespace KrakenRefinement.Model.Sse

/-! ## `pshufd` on natural numbers -/

theorem loghead_nat (n : Nat) (hn : 0 < n) (x : Nat) :
    loghead_int (n : Int) (x : Int) = ((x % 2 ^ n : Nat) : Int) := by
  have : ((n : Int) == 0) = false := by simp; omega
  simp only [loghead_int, this, BitVec.toNatInt, Sail.get_slice_int]
  simp only [Int.natCast_emod, Int.natCast_pow]
  simp
  exact Int.emod_emod_of_dvd _ ⟨2, by rw [Int.pow_succ]⟩

theorem logtail_nat (n : Nat) (x : Nat) :
    logtail_int (n : Int) (x : Int) = ((x / 2 ^ n : Nat) : Int) := by
  simp only [logtail_int, _shr_int_general, Int.shiftr]
  simp [iterate_div2]

theorem logtail2 (x : Nat) : logtail_int 2 (x : Int) = ((x / 4 : Nat) : Int) := logtail_nat 2 x

theorem loghead2 (x : Nat) : loghead_int 2 (x : Int) = ((x % 4 : Nat) : Int) :=
  loghead_nat 2 (by decide) x

theorem logtail32m (m x : Nat) :
    logtail_int (32 * (m : Int)) (x : Int) = ((x / 2 ^ (32 * m) : Nat) : Int) := by
  rw [show (32 : Int) * m = ((32 * m : Nat) : Int) by simp]; exact logtail_nat _ x

theorem or_shift (a b n : Nat) (ha : a < 2 ^ n) : a ||| b <<< n = a + 2 ^ n * b := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.mul_comm]; omega

/-- Kraken's `ofLanes` at 128 bits and 32-bit lanes, as a natural number. -/
theorem ofLanes4_toNat (f : Nat → BitVec 32) :
    (BitVec.ofLanes 128 32 f).toNat =
      (f 0).toNat + 2 ^ 32 * ((f 1).toNat + 2 ^ 32 * ((f 2).toNat + 2 ^ 32 * (f 3).toNat)) := by
  simp only [BitVec.ofLanes, List.range, List.range.loop, List.foldl, BitVec.toNat_or,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or]
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  generalize (f 0).toNat = a at *
  generalize (f 1).toNat = b at *
  generalize (f 2).toNat = c at *
  generalize (f 3).toNat = d at *
  have m : ∀ x, x < 2 ^ 32 → x % 2 ^ 128 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  have e : ∀ x n, x < 2 ^ 32 → n ≤ 96 → x <<< n % 2 ^ 128 = x <<< n := fun x n hx hn => by
    rw [Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt
    have h1 : 2 ^ n ≤ 2 ^ 96 := Nat.pow_le_pow_right (by decide) hn
    have h2 : x * 2 ^ n ≤ x * 2 ^ 96 := Nat.mul_le_mul_left _ h1
    have h3 : x * 2 ^ 96 < 2 ^ 32 * 2 ^ 96 := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    have h4 : (2 : Nat) ^ 32 * 2 ^ 96 = 2 ^ 128 := by rw [← Nat.pow_add]
    omega
  rw [m a h0, m b h1, m c h2, m d h3, e a _ h0 (by omega), e b _ h1 (by omega),
    e c _ h2 (by omega), e d _ h3 (by omega)]
  simp only [Nat.mul_zero, Nat.shiftLeft_zero, Nat.mul_one]
  rw [or_shift a b 32 h0, or_shift _ c (32 * 2) (by omega), or_shift _ d (32 * 3) (by omega)]
  omega

theorem lane32_toNat (v : BitVec 128) (s : Nat) :
    (v.lane 32 s).toNat = v.toNat / 2 ^ (32 * s) % 2 ^ 32 := by
  simp [BitVec.lane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The model's `pshufd` is Kraken's `shuffleDwords` at 128 bits, for every source and every
immediate. -/
theorem pshufd_eq (src : BitVec 128) (imm : BitVec 8) :
    pshufd src imm = BitVec.toNatInt (src.shuffleDwords imm) := by
  have h8 : loghead_bits 8 imm = imm := by
    simp [loghead_bits, sail_mask, Sail.BitVec.truncate, Sail.BitVec.length]
  have h2 : BitVec.toNatInt (loghead_bits 2 imm) = ((imm.toNat % 4 : Nat) : Int) := by
    simp [loghead_bits, sail_mask, Sail.BitVec.truncate, Sail.BitVec.length, BitVec.toNatInt]
  simp only [BitVec.shuffleDwords]
  rw [BitVec.toNatInt, ofLanes4_toNat]
  simp only [lane32_toNat]
  simp only [pshufd, logapp, h8, h2]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, logtail2, loghead2, logtail32m,
    loghead_nat 32 (by decide)]
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow, Nat.mul_zero,
    Nat.zero_add, Nat.div_one]
  generalize src.toNat / 2 ^ (32 * (imm.toNat % 4)) % 2 ^ 32 = a
  generalize src.toNat / 2 ^ (32 * (imm.toNat / 4 % 4)) % 2 ^ 32 = b
  generalize src.toNat / 2 ^ (32 * (imm.toNat / 16 % 4)) % 2 ^ 32 = c
  generalize src.toNat / 2 ^ (32 * (imm.toNat / 64 % 4)) % 2 ^ 32 = d
  rw [show ((2 : Int) ^ ((32 : Nat) : Int)) = 4294967296 from rfl]
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

/-! ## Dispatch -/

section Dispatch
variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_66_FE (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x66#8 rex 0xFE#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE2"] pm pf rex 0xFE#8 modrm sib
          if ((feature_flags_fn [":SSE2"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_paddb_paddw_paddd_paddq_sse pm sr tr pf rex 0xFE#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_66_70 (pm sr tr pf rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf 0x66#8 rex 0x70#8 modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE2"] pm pf rex 0x70#8 modrm sib
          if ((feature_flags_fn [":SSE2"]) == 0 : Bool) then x86_fault "(:UD)" else pure ()
          x86_pshufd pm sr tr pf rex 0x70#8 modrm sib) := rfl

end Dispatch

/-! ## The handlers at mod = 11 -/

variable [SailChoice]

omit [SailChoice] in
theorem toNatInt_toNat {n : Nat} (v : BitVec n) : (BitVec.toNatInt v).toNat = v.toNat := rfl

omit [SailChoice] in
theorem trunc_zext8 (v : BitVec 8) : Sail.BitVec.truncate (Sail.BitVec.zeroExtend v 256) 8 = v := by
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

/-- The model state after writing `v` over the low 128 bits of `xmm[d]` and `rip := x`. -/
def xmmSet (σ : XState) (Z : Vector (BitVec 512) 32) (d : BitVec 4) (v : BitVec 128)
    (x : BitVec 64) : XState :=
  { σ with regs := (σ.regs.insert .zmms (Z.set d.toNat
      ((Z[d.toNat]'(by omega)).replaceLow v) (by omega))).insert .rip x }

/-- `66 0F FE /r` (`paddd`) with a register source:
`xmm[reg] := packedBinOp 32 (· + ·) xmm[reg] xmm[rm]` (low 128 bits). -/
theorem paddd_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_paddb_paddw_paddd_paddq_sse .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0xFE#8 modrm sib).run σ = .ok ()
      (xmmSet σ Z (reg_index (_get_modr_m_reg modrm) rex 2#2)
        (BitVec.packedBinOp 32 (· + ·)
          ((Z[(reg_index (_get_modr_m_reg modrm) rex 2#2).toNat]'(by omega)).setWidth 128)
          ((Z[(reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat]'(by omega)).setWidth 128))
        (pc + BitVec.ofNat 64 L)) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hip0 : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 0)).run σ = .ok ((pc + BitVec.ofNat 64 L).setWidth 48) σ :=
    add_to_iptr_off σ pc L 0 hcL (by decide) hcL
  have e0 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  have e16 : bits_of_int (16 : Int) 5 = 0b10000#5 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  simp only [x86_paddb_paddw_paddd_paddq_sse, run_bind, select_segment_register_pf hseg hadr,
    hadr, BitVec.reduceBEq, hmod, t16, e16, xmmi_size16_run hz, operand_xmm_run hz,
    truncate_zeroExtend_128, e0, hip0, check_instruction_length_ok L hL hc0 hcL, is_some,
    Bool.false_eq_true, ↓reduceIte]
  simp +decide only [↓reduceIte]
  rw [show (8 * 16 : Int) = ((128 : Nat) : Int) from rfl, nat_of_int_natCast]
  simp only [run_bind, run_pure, toNatInt_toNat]
  rw [simd_add_spec_packed (B := 128) (k := 4) rfl (by decide)]
  simp only [run_pure, nat_of_int_natCast]
  have hw := write_xmmi_size16_run hz (reg_index (_get_modr_m_reg modrm) rex 2#2)
    (BitVec.packedBinOp 32 (· + ·)
      ((Z[(reg_index (_get_modr_m_reg modrm) rex 2#2).toNat]'(by omega)).setWidth 128)
      ((Z[(reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat]'(by omega)).setWidth 128))
  rw [toNatInt_toNat] at hw
  rw [hw]
  exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL (log_insert_zmms h _)

/-- `66 0F 70 /r ib` (`pshufd`) with a register source, `L` bytes up to and including the ModRM
byte and the immediate `ib` at `pc + L`: `xmm[reg] := xmm[rm].shuffleDwords ib` (low 128 bits). -/
theorem pshufd_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L : Nat) (hL : L + 1 ≤ 15)
    (hc : ∀ k ≤ L + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib ib : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    (hib : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some ib)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_pshufd .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0x70#8
        modrm sib).run σ = .ok ()
      (xmmSet σ Z (reg_index (_get_modr_m_reg modrm) rex 2#2)
        (((Z[(reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat]'(by omega)).setWidth
          128).shuffleDwords ib)
        (pc + BitVec.ofNat 64 (L + 1))) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (Nat.le_refl _)
  have hip0 : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 0)).run σ = .ok ((pc + BitVec.ofNat 64 L).setWidth 48) σ :=
    add_to_iptr_off σ pc L 0 hcL (by decide) hcL
  have e0 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  have e16 : bits_of_int (16 : Int) 5 = 0b10000#5 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  simp only [x86_pshufd, run_bind, select_segment_register_pf hseg hadr,
    hadr, BitVec.reduceBEq, hmod, t16, e16, operand_xmm_run hz,
    truncate_zeroExtend_128, e0, hip0,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 L).setWidth 48) 64 =
      pc + BitVec.ofNat 64 L from hcL,
    rme_size1_run h hrip hcL (fun _ => ib) hib 1 (by decide), run_pure, trunc_zext8, rbAcc_one,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1,
    check_instruction_length_ok (L + 1) hL hc0 hcL1, is_some, Bool.false_eq_true, ↓reduceIte,
    pshufd_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, nat_of_int_natCast]
  have hw := write_xmmi_size16_run hz (reg_index (_get_modr_m_reg modrm) rex 2#2)
    (((Z[(reg_index (_get_modr_m_r_m modrm) rex 0#2).toNat]'(by omega)).setWidth 128).shuffleDwords
      ib)
  rw [toNatInt_toNat] at hw
  rw [hw]
  exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL1 (log_insert_zmms h _)

end KrakenRefinement.Model.Sse
