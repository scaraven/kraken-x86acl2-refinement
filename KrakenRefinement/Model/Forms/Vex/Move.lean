import KrakenRefinement.Model.Lib.Vex
import KrakenRefinement.Model.Forms.Sse.Move

/-!
# C-1 `vmovups`/`vmovdqu` between registers, model side

`VEX.0F 10`/`11` (`vmovups`, pp = 0) and `VEX.F3.0F 6F`/`7F` (`vmovdqu`, pp = 2) with
VEX.vvvv = 1111 and a register `rm` operand (mod = 11). The dispatch lemmas take any prefix
vector with the decoded fields `d` (`VexDec.Holds`); the handler lemmas give the state after the
move: the destination's low 128 (VEX.L = 0) or 256 (VEX.L = 1) bits are the source's, the bits
above are cleared (register types 2 and 3).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Vex

theorem l_cases (l : BitVec 1) : l = 0#1 ∨ l = 1#1 := by
  have := l.isLt; rcases l with ⟨⟨_ | _ | n, h⟩⟩ <;> simp_all <;> omega

variable [SailChoice]

/-! ## Dispatch -/

/-- `vex_0f_execute` on a move opcode (`10`, `11`, `6F`, `7F`) with VEX.vvvv = 1111 and the
opcode's pp (0 for `10`/`11`, 2 for `6F`/`7F`): the exception check, then handler `f`. -/
theorem dispatch_vmov (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    (hv : d.vvvv = 0xF#4) (op : BitVec 8) (pp : BitVec 2)
    (hop : op = 0x10#8 ∧ pp = 0 ∨ op = 0x11#8 ∧ pp = 0 ∨ op = 0x6F#8 ∧ pp = 2 ∨
      op = 0x7F#8 ∧ pp = 2) (hpp : d.pp = pp) :
    vex_0f_execute pm sr tr pf rex vp op modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-4" [":AVX"] pm pf rex op modrm sib
          (if op = 0x10#8 ∨ op = 0x6F#8 then x86_vmovups_vmovupd_vmovdqu_vex_a
            else x86_vmovups_vmovupd_vmovdqu_vex_b) pm sr tr pf rex vp op modrm sib) := by
  rcases l_cases d.l with hl | hl <;>
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp +decide only [vex_0f_execute, ext_vex_0f_execute, Bool.false_eq_true, ↓reduceIte, hd.vvvv,
    hd.pp, hd.l, hv, hpp, hl, pure_bind]


/-! ## The handlers at mod = 11 -/

/-- The operand width in bits selected by VEX.L. -/
def lBits (l : BitVec 1) : Nat := if l = 1#1 then 256 else 128

omit [SailChoice] in
theorem lBits_cases (l : BitVec 1) : lBits l = 128 ∨ lBits l = 256 := by
  unfold lBits; split <;> simp

/-- The model state after a VEX move of the low `B` bits from `zmm[s]` to `zmm[d]` (the bits
above cleared) and `rip := x`. -/
def vecMove (σ : XState) (Z : Vector (BitVec 512) 32) (d s : BitVec 4) (B : Nat) (x : BitVec 64) :
    XState :=
  { σ with regs := (σ.regs.insert .zmms (Z.set d.toNat
      (Sail.BitVec.zeroExtend ((Z[s.toNat]'(by omega)).setWidth B) 512) (by omega))).insert .rip x }

omit [SailChoice] in
theorem setWidth_truncate_zeroExtend (x : BitVec 512) (B : Nat) (hB : B ≤ 256) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (x.setWidth B) 512) 256).setWidth B =
      x.setWidth B := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi, show i < 256 by omega,
    show i < 512 by omega]

theorem operand_size_vex {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) :
    (do if ((← vex_get_l vp) == 1#1 : Bool) then pure (32 : Int) else pure 16 : SailM Int) =
      pure (if d.l = 1#1 then 32 else 16) := by
  rcases l_cases d.l with hl | hl <;> simp +decide [hd.l, hl]

/-- The load handler (`VEX 10`/`6F`) with a register source: `zmm[reg] := zmm[rm]` (low
`lBits d.l` bits, the rest cleared). -/
theorem vmov_a_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp)
    {rex modrm sib op : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovups_vmovupd_vmovdqu_vex_a .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp op modrm sib).run σ = .ok ()
      (vecMove σ Z (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2)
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
  have b16 : bits_of_int ((Int.toNat 16 : Nat) : Int) 7 = 16#7 := rfl
  have b32 : bits_of_int ((Int.toNat 32 : Nat) : Int) 7 = 32#7 := rfl
  have c16 : bits_of_int (16 : Int) 7 = 16#7 := rfl
  have c32 : bits_of_int (32 : Int) 7 = 32#7 := rfl
  rcases l_cases d.l with hl | hl <;>
  · simp only [x86_vmovups_vmovupd_vmovdqu_vex_a, run_bind, select_segment_register_pf hseg hadr,
      rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hmod, hl,
      lBits]
    simp +decide only [x86_operand_from_modr_m_and_sib_bytes, ↓reduceIte, run_bind, run_pure,
      hM, hR, b16, b32, c16, c32,
      zmmi_size_run hz iM 16#7 128 (.inl ⟨rfl, rfl⟩), zmmi_size_run hz iM 32#7 256 (.inr ⟨rfl, rfl⟩),
      e0, hip0, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true,
      write_zmmi_size_run hz iR _ 16#7 2 128 (.inl ⟨rfl, rfl, rfl⟩),
      write_zmmi_size_run hz iR _ 32#7 3 256 (.inr ⟨rfl, rfl, rfl⟩)]
    rw [setWidth_truncate_zeroExtend _ _ (by omega)]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL
      (Sse.log_insert_zmms h _)

/-- The store handler (`VEX 11`/`7F`) with a register destination: `zmm[rm] := zmm[reg]` (low
`lBits d.l` bits, the rest cleared). -/
theorem vmov_b_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp)
    {rex modrm sib op : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovups_vmovupd_vmovdqu_vex_b .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp op modrm sib).run σ = .ok ()
      (vecMove σ Z (reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2)
        (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2) (lBits d.l)
        (pc + BitVec.ofNat 64 L)) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hip0 : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 0)).run σ = .ok ((pc + BitVec.ofNat 64 L).setWidth 48) σ :=
    add_to_iptr_off σ pc L 0 hcL (by decide) hcL
  have e0 : bits_of_int (0 : Int) 48 = BitVec.ofNat 48 0 := rfl
  generalize hR : reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = iR
  generalize hM : reg_index (_get_modr_m_r_m modrm) (bits_of_int d.rex 8) 0#2 = iM
  have c16 : bits_of_int (16 : Int) 7 = 16#7 := rfl
  have c32 : bits_of_int (32 : Int) 7 = 32#7 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  have t32 : Int.toNat 32 = 32 := rfl
  have d16 : bits_of_int ((16 : Nat) : Int) 7 = 16#7 := rfl
  have d32 : bits_of_int ((32 : Nat) : Int) 7 = 32#7 := rfl
  have r2 : ((2 : Nat) : Int) = 2 := rfl
  have r3 : ((3 : Nat) : Int) = 3 := rfl
  rcases l_cases d.l with hl | hl <;>
  · simp only [x86_vmovups_vmovupd_vmovdqu_vex_b, run_bind, select_segment_register_pf hseg hadr,
      rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hmod, hl,
      lBits]
    simp +decide only [x86_operand_from_modr_m_and_sib_bytes, x86_operand_to_zmm_mem, ↓reduceIte,
      run_bind, run_pure, hM, hR, c16, c32, t16, t32, d16, d32, r2, r3,
      zmmi_size_run hz iM 16#7 128 (.inl ⟨rfl, rfl⟩), zmmi_size_run hz iM 32#7 256 (.inr ⟨rfl, rfl⟩),
      zmmi_size_run hz iR 16#7 128 (.inl ⟨rfl, rfl⟩), zmmi_size_run hz iR 32#7 256 (.inr ⟨rfl, rfl⟩),
      e0, hip0, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true,
      write_zmmi_size_run hz iM _ 16#7 2 128 (.inl ⟨rfl, rfl, rfl⟩),
      write_zmmi_size_run hz iM _ 32#7 3 256 (.inr ⟨rfl, rfl, rfl⟩)]
    rw [setWidth_truncate_zeroExtend _ _ (by omega)]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL
      (Sse.log_insert_zmms h _)

end KrakenRefinement.Model.Vex
