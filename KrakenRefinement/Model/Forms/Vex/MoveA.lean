import KrakenRefinement.Model.Forms.Vex.MoveMem

/-!
# `vmovaps`/`vmovdqa` (VEX), model side

`VEX.0F 28`/`29` (`vmovaps`, pp = 0) and `VEX.66.0F 6F`/`7F` (`vmovdqa`, pp = 1) dispatch to
`x86_vmovaps_vmovapd_vmovdqa_vex_a`/`_b`, which are `x86_vmovups_vmovupd_vmovdqu_vex_a`/`_b`
with `inst_ac? = true` (and another context string). With rflags.AC = 0 (`UserMode64`) the model
checks no alignment (`alignment_checking_enabled_p_run`), so the lemmas below are those of
`Model/Forms/Vex/Move.lean` and `MoveMem.lean` for these handlers, with the same statements; an
operand that is not 16- (xmm) or 32-byte (ymm) aligned is read and written as by `vmovups`, where
the processor raises #GP (issue I-9).

* `dispatch_vmova`: `vex_0f_execute` on `28`/`29` (pp = 0) and `6F`/`7F` (pp = 1);
* `vmova_a_rr_run`, `vmova_b_rr_run`: the register moves (mod = 11);
* `operand_zmm_mem_run_ac`: `operand_zmm_mem_run` for either `inst_ac?`;
* `vmova_a_mem_run`, `vmova_b_mem_run`: the load (xmm, ymm) and the xmm store.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

/-- `vex_0f_execute` on an aligned-move opcode (`28`, `29` with pp = 0; `6F`, `7F` with pp = 1)
and VEX.vvvv = 1111: the exception check, then the load (`28`/`6F`) or store (`29`/`7F`) handler. -/
theorem dispatch_vmova (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    (hv : d.vvvv = 0xF#4) (op : BitVec 8) (pp : BitVec 2)
    (hop : op = 0x28#8 ∧ pp = 0 ∨ op = 0x29#8 ∧ pp = 0 ∨ op = 0x6F#8 ∧ pp = 1 ∨
      op = 0x7F#8 ∧ pp = 1) (hpp : d.pp = pp) :
    vex_0f_execute pm sr tr pf rex vp op modrm sib =
      (do chk_exc_fn ":LEGACY" ":TYPE-1" [":AVX"] pm pf rex op modrm sib
          (if op = 0x28#8 ∨ op = 0x6F#8 then x86_vmovaps_vmovapd_vmovdqa_vex_a
            else x86_vmovaps_vmovapd_vmovdqa_vex_b) pm sr tr pf rex vp op modrm sib) := by
  rcases l_cases d.l with hl | hl <;>
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp +decide only [vex_0f_execute, ext_vex_0f_execute, Bool.false_eq_true, ↓reduceIte, hd.vvvv,
    hd.pp, hd.l, hv, hpp, hl, pure_bind]

/-- The load handler (`VEX 28`/`66 6F`) with a register source: `zmm[reg] := zmm[rm]` (low
`lBits d.l` bits, the rest cleared). -/
theorem vmova_a_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp)
    {rex modrm sib op : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovaps_vmovapd_vmovdqa_vex_a .Mode_64bit (pc.setWidth 48)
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
  · simp only [x86_vmovaps_vmovapd_vmovdqa_vex_a, run_bind, select_segment_register_pf hseg hadr,
      rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hmod, hl,
      lBits]
    simp +decide only [x86_operand_from_modr_m_and_sib_bytes, ↓reduceIte, run_bind, run_pure,
      hM, hR, b16, b32, c16, c32,
      zmmi_size_run hz iM 16#7 128 (.inl ⟨rfl, rfl⟩),
      zmmi_size_run hz iM 32#7 256 (.inr ⟨rfl, rfl⟩),
      e0, hip0, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true,
      write_zmmi_size_run hz iR _ 16#7 2 128 (.inl ⟨rfl, rfl, rfl⟩),
      write_zmmi_size_run hz iR _ 32#7 3 256 (.inr ⟨rfl, rfl, rfl⟩)]
    rw [setWidth_truncate_zeroExtend _ _ (by omega)]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL
      (Sse.log_insert_zmms h _)

/-- The store handler (`VEX 29`/`66 7F`) with a register destination: `zmm[rm] := zmm[reg]` (low
`lBits d.l` bits, the rest cleared). -/
theorem vmova_b_rr_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp)
    {rex modrm sib op : BitVec 8} (hmod : _get_modr_m_mod modrm = 3#2)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovaps_vmovapd_vmovdqa_vex_b .Mode_64bit (pc.setWidth 48)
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
  · simp only [x86_vmovaps_vmovapd_vmovdqa_vex_b, run_bind, select_segment_register_pf hseg hadr,
      rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hmod, hl,
      lBits]
    simp +decide only [x86_operand_from_modr_m_and_sib_bytes, x86_operand_to_zmm_mem,
      ↓reduceIte,
      run_bind, run_pure, hM, hR, c16, c32, t16, t32, d16, d32, r2, r3,
      zmmi_size_run hz iM 16#7 128 (.inl ⟨rfl, rfl⟩),
      zmmi_size_run hz iM 32#7 256 (.inr ⟨rfl, rfl⟩),
      zmmi_size_run hz iR 16#7 128 (.inl ⟨rfl, rfl⟩),
      zmmi_size_run hz iR 32#7 256 (.inr ⟨rfl, rfl⟩),
      e0, hip0, check_instruction_length_ok L hL hc0 hcL, is_some, Bool.false_eq_true,
      write_zmmi_size_run hz iM _ 16#7 2 128 (.inl ⟨rfl, rfl, rfl⟩),
      write_zmmi_size_run hz iM _ 32#7 3 256 (.inr ⟨rfl, rfl, rfl⟩)]
    rw [setWidth_truncate_zeroExtend _ _ (by omega)]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcL
      (Sse.log_insert_zmms h _)

/-- `operand_zmm_mem_run` for either value of `inst_ac?`: with rflags.AC = 0 it is not used. -/
theorem operand_zmm_mem_run_ac {σ : XState} (h : UserMode64 σ) (rt nb seg : Nat) (ac : Bool)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit false tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) {w : BitVec 256}
    (hr : (rme_size .Mode_64bit nb ea seg ":R" false { mem_ptr? := false }).run σ = .ok w σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit rt nb ac false seg false tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
      .ok (Sail.BitVec.zeroExtend w 512, (n : Int), ea) σ := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [x86_operand_from_modr_m_and_sib_bytes, hm3, Bool.false_eq_true, ↓reduceIte, run_bind,
    run_pure, hea, alignment_checking_enabled_p_run h, Bool.and_false, hr]

/-- The load handler (`VEX 28`/`66 6F`) with a memory source: `zmm[reg]` gets the low `lBits d.l`
bits of `w`, the `rme_size` result at operand size 16 (VEX.L = 0) or 32 (VEX.L = 1), with the
bits above cleared; then `rip` advances past the displacement. -/
theorem vmova_a_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L n : Nat) (hn : n ≤ 4)
    (hLn : L + n ≤ 15) (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp)
    {rex modrm sib op : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48)
      (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    {w : BitVec 256} (hr : ∀ seg, (seg == 4 || seg == 5) = false →
      (rme_size .Mode_64bit (if d.l = 1#1 then 32 else 16) ea seg ":R" false
        { mem_ptr? := false }).run σ = .ok w σ)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovaps_vmovapd_vmovdqa_vex_a .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp op modrm sib).run σ = .ok ()
      (vecLoad σ Z (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2)
        (w.setWidth (lBits d.l)) (pc + BitVec.ofNat 64 (L + n))) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  generalize hR : reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = iR
  have c16 : bits_of_int (16 : Int) 7 = 16#7 := rfl
  have c32 : bits_of_int (32 : Int) 7 = 32#7 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  have t32 : Int.toNat 32 = 32 := rfl
  have hrd := fun rt seg hs => operand_zmm_mem_run_ac (n := n) h rt _ seg true
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea (hr seg hs)
  rcases l_cases d.l with hl | hl <;>
  · simp +decide only [hl, ↓reduceIte] at hr hrd
    rw [hl]
    simp +decide only [x86_vmovaps_vmovapd_vmovdqa_vex_a, run_bind,
      select_segment_register_pf hseg hadr, rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd,
      hadr, BitVec.reduceBEq, hl, lBits]
    simp +decide only [↓reduceIte, run_bind, hR, c16, c32, t16, t32,
      hrd _ _ (seg_ok _), truncate_zeroExtend_256, e48, hip,
      check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
      write_zmmi_size_run hz iR _ 16#7 2 128 (.inl ⟨rfl, rfl, rfl⟩),
      write_zmmi_size_run hz iR _ 32#7 3 256 (.inr ⟨rfl, rfl, rfl⟩)]
    exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcn
      (Sse.log_insert_zmms h _)

/-- The store handler (`VEX 29`/`66 7F`) at VEX.L = 0 with a memory destination: the 16 bytes at
`ea` are read (the value is dropped), then the low 128 bits of `xmm[reg]` are written there, and
`rip` advances past the displacement. -/
theorem vmova_b_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {vp : BitVec 24} {d : VexDec} (hd : d.Holds vp) (hl : d.l = 0#1)
    {rex modrm sib op : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48)
      (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
        .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 15, Canonical (ea + BitVec.ofNat 64 k)) (fb : Nat → BitVec 8)
    (hmem : ∀ k < 16, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (fb k))
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_vmovaps_vmovapd_vmovdqa_vex_b .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex vp op modrm sib).run σ = .ok ()
      { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + n)),
               mem := wrN 16 σ.mem ea (Sse.xmmVal Z
                 (reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2)) } := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  generalize hR : reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = iR
  have c16 : bits_of_int (16 : Int) 7 = 16#7 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  have hrd := fun seg hs => operand_zmm_mem_run_ac (n := n) h 2 16 seg true
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea
    (Sse.rme_size16_run h hrip hcea fb hmem seg hs ":R" { mem_ptr? := false })
  have hw := fun seg hs => Sse.wme_size16_run h hrip hcea seg hs
    ((Z[iR.toNat]'(by omega)).setWidth 128) { mem_ptr? := false }
  have hv : bits_of_int (((BitVec.toNatInt (Sail.BitVec.truncate (Sail.BitVec.zeroExtend
      ((Z[iR.toNat]'(by omega)).setWidth 128) 512) 256)).toNat : Nat) : Int) 256 =
      BitVec.setWidth 256 ((Z[iR.toNat]'(by omega)).setWidth 128) := by
    rw [bits_of_int_toNatInt_setWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, hi]
  simp only [x86_vmovaps_vmovapd_vmovdqa_vex_b, run_bind, select_segment_register_pf hseg hadr,
    rex_byte_from_vex_eq hd, run_pure, operand_size_vex hd, hadr, BitVec.reduceBEq, hl]
  simp +decide only [↓reduceIte, run_bind, run_pure, hR, c16, t16,
    zmmi_size_run hz iR 16#7 128 (.inl ⟨rfl, rfl⟩), hrd _ (seg_ok _), e48, hip,
    check_instruction_length_ok (L + n) hLn hc0 hcn, is_some, Bool.false_eq_true,
    x86_operand_to_zmm_mem, hm3, alignment_checking_enabled_p_run h, Bool.and_false, hv,
    hw _ (seg_ok _)]
  exact write_iptr_run (σ := { σ with mem := _ }) hcn h.log_register_writes

end KrakenRefinement.Model.Vex
