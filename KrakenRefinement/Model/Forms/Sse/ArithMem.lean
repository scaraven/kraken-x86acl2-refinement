import KrakenRefinement.Model.Forms.Sse.Arith
import KrakenRefinement.Model.Forms.Sse.MoveMem

/-!
# E14 legacy SSE `paddd` and `pshufd` with a memory source, model side

`paddd xmm, m128` (`66 0F FE /r`, mod ≠ 11) and `pshufd xmm, m128, imm8` (`66 0F 70 /r ib`,
mod ≠ 11), after decode, from an effective-address run `hea` (`n` displacement bytes): the
16 bytes at `ea` are read without an alignment check (rflags.AC = 0 under `UserMode64`; the
processor requires 16-byte alignment, issue I-9), then combined as in the register forms
(`Model/Forms/Sse/Arith.lean`).

`pshufd`'s handler computes the address with one trailing immediate byte (`num_imm_bytes = 1`),
which matters only for a rip-relative operand (mod = 00, r/m = 101); `effective_addr_imm` shows
the address is the same as with no immediate byte for every other ModRM byte.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Simd

namespace KrakenRefinement.Model.Sse

variable [SailChoice]

/-- Outside the rip-relative case, the model's effective address does not depend on the number
of immediate bytes. -/
theorem effective_addr_imm (tr : BitVec 48) (rex : BitVec 8) (rm : BitVec 3) (md : BitVec 2)
    (sib : BitVec 8) (i j : BitVec 3) (h : md = 0#2 → rm ≠ 5#3) :
    x86_effective_addr .Mode_64bit false tr rex rm md sib i =
      x86_effective_addr .Mode_64bit false tr rex rm md sib j := by
  by_cases h0 : md = 0#2
  · have h5 := h h0
    subst h0
    have h5' : eq_bits_nat rm 5 = false := by
      have : rm.toNat ≠ 5 := fun h' => h5 (BitVec.eq_of_toNat_eq h')
      simp [eq_bits_nat, BitVec.toNatInt]; omega
    simp only [x86_effective_addr, x86_effective_addr_32_64, h5', Bool.false_eq_true, ↓reduceIte]
  · have h0' : eq_bits_nat md 0 = false := by
      have : md.toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq h')
      simp [eq_bits_nat, BitVec.toNatInt]; omega
    simp only [x86_effective_addr, x86_effective_addr_32_64, h0', Bool.false_eq_true, ↓reduceIte]

/-- `operand_xmm_mem_run` with `i` immediate bytes after the operand. -/
theorem operand_xmm_mem_run_imm {σ : XState} (h : UserMode64 σ) (seg : Nat) (ac : Bool)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (i : BitVec 3) {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit false tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib i).run σ = .ok (ea, (n : Int)) σ) {w : BitVec 256}
    (hr : (rme_size .Mode_64bit 16 ea seg ":R" false { mem_ptr? := false }).run σ = .ok w σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 1 16 ac false seg false tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib i).run σ =
      .ok (Sail.BitVec.zeroExtend w 512, (n : Int), ea) σ := by
  have hm3 : (_get_modr_m_mod modrm == 3#2) = false := by simpa using hmod3
  simp only [x86_operand_from_modr_m_and_sib_bytes, hm3, Bool.false_eq_true, ↓reduceIte, run_bind,
    run_pure, hea, alignment_checking_enabled_p_run h, Bool.and_false, hr]

/-- `66 0F FE /r` (`paddd`) with a memory source: the 16 bytes `fb 0 .. fb 15` at `ea` are added
lane-wise to the low 128 bits of `xmm[reg]`, then `rip` advances past the displacement. -/
theorem paddd_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n ≤ 15)
    (hc : ∀ k ≤ L + n, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 15, Canonical (ea + BitVec.ofNat 64 k)) (fb : Nat → BitVec 8)
    (hmem : ∀ k < 16, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (fb k))
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_paddb_paddw_paddd_paddq_sse .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0xFE#8 modrm sib).run σ = .ok ()
      (xmmSet σ Z (reg_index (_get_modr_m_reg modrm) rex 2#2)
        (BitVec.packedBinOp 32 (· + ·)
          ((Z[(reg_index (_get_modr_m_reg modrm) rex 2#2).toNat]'(by omega)).setWidth 128)
          (rbAcc 16 fb 16))
        (pc + BitVec.ofNat 64 (L + n))) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have e16 : bits_of_int (16 : Int) 5 = 0b10000#5 := rfl
  have t16 : Int.toNat 16 = 16 := rfl
  have hrd := fun seg hs => operand_xmm_mem_run (n := n) h seg true
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 hea
    (rme_size16_run h hrip hcea fb hmem seg hs ":R" { mem_ptr? := false })
  simp only [x86_paddb_paddw_paddd_paddq_sse, run_bind, select_segment_register_pf hseg hadr,
    hadr, BitVec.reduceBEq, t16, e16, xmmi_size16_run hz, hrd _ (seg_ok _),
    truncate_zeroExtend2_128, e48, hip, check_instruction_length_ok (L + n) hLn hc0 hcn, is_some,
    Bool.false_eq_true, ↓reduceIte]
  simp +decide only [↓reduceIte]
  rw [show (8 * 16 : Int) = ((128 : Nat) : Int) from rfl, nat_of_int_natCast]
  simp only [run_bind, run_pure, toNatInt_toNat]
  rw [simd_add_spec_packed (B := 128) (k := 4) rfl (by decide)]
  simp only [run_pure, nat_of_int_natCast]
  have hw := write_xmmi_size16_run hz (reg_index (_get_modr_m_reg modrm) rex 2#2)
    (BitVec.packedBinOp 32 (· + ·)
      ((Z[(reg_index (_get_modr_m_reg modrm) rex 2#2).toNat]'(by omega)).setWidth 128)
      (rbAcc 16 fb 16))
  rw [toNatInt_toNat] at hw
  rw [hw]
  exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcn (log_insert_zmms h _)

/-- `66 0F 70 /r ib` (`pshufd`) with a memory source (not rip-relative), the immediate `ib` after
the displacement: `xmm[reg] := (fb 0 .. fb 15).shuffleDwords ib` (low 128 bits). -/
theorem pshufd_mem_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 1 ≤ 15)
    (hc : ∀ k ≤ L + n + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib ib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    (hrel : _get_modr_m_mod modrm = 0#2 → _get_modr_m_r_m modrm ≠ 5#3) {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hcea : ∀ k ≤ 15, Canonical (ea + BitVec.ofNat 64 k)) (fb : Nat → BitVec 8)
    (hmem : ∀ k < 16, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (fb k))
    (hib : σ.mem[memKey (pc + BitVec.ofNat 64 (L + n))]? = some ib)
    {Z : Vector (BitVec 512) 32} (hz : σ.regs.get? .zmms = some Z) :
    (x86_pshufd .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex 0x70#8
        modrm sib).run σ = .ok ()
      (xmmSet σ Z (reg_index (_get_modr_m_reg modrm) rex 2#2) ((rbAcc 16 fb 16).shuffleDwords ib)
        (pc + BitVec.ofNat 64 (L + n + 1))) := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcn : Canonical (pc + BitVec.ofNat 64 (L + n)) := hc (L + n) (by omega)
  have hcn1 : Canonical (pc + BitVec.ofNat 64 (L + n + 1)) := hc (L + n + 1) (Nat.le_refl _)
  have hip : (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)
      (BitVec.ofNat 48 n)).run σ = .ok ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) σ :=
    add_to_iptr_off σ pc L n hcL (by omega) hcn
  have e48 : bits_of_int (n : Int) 48 = BitVec.ofNat 48 n := bits_of_int_natCast n 48
  have t16 : Int.toNat 16 = 16 := rfl
  have e16 : bits_of_int (16 : Int) 5 = 0b10000#5 := rfl
  have hea1 := effective_addr_imm ((pc + BitVec.ofNat 64 L).setWidth 48) rex
    (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 1#3 0#3 hrel
  rw [← hea1] at hea
  have hrd := fun seg hs => operand_xmm_mem_run_imm (n := n) h seg true
    ((pc + BitVec.ofNat 64 L).setWidth 48) hmod3 1#3 hea
    (rme_size16_run h hrip hcea fb hmem seg hs ":R" { mem_ptr? := false })
  simp only [x86_pshufd, run_bind, select_segment_register_pf hseg hadr,
    hadr, BitVec.reduceBEq, t16, e16, hrd _ (seg_ok _), truncate_zeroExtend2_128, e48, hip,
    show Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (L + n)).setWidth 48) 64 =
      pc + BitVec.ofNat 64 (L + n) from hcn,
    rme_size1_run h hrip hcn (fun _ => ib) hib 1 (by decide), run_pure, trunc_zext8, rbAcc_one,
    add_to_iptr_off σ pc (L + n) 1 hcn (by decide) hcn1,
    check_instruction_length_ok (L + n + 1) hLn hc0 hcn1, is_some, Bool.false_eq_true, ↓reduceIte,
    pshufd_eq, BitVec.toNatInt, Int.ofNat_eq_natCast, nat_of_int_natCast]
  have hw := write_xmmi_size16_run hz (reg_index (_get_modr_m_reg modrm) rex 2#2)
    ((rbAcc 16 fb 16).shuffleDwords ib)
  rw [toNatInt_toNat] at hw
  rw [hw]
  exact write_iptr_run (σ := { σ with regs := σ.regs.insert .zmms _ }) hcn1 (log_insert_zmms h _)

end KrakenRefinement.Model.Sse
