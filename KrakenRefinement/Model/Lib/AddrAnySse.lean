import KrakenRefinement.Model.Forms.Sse.ArithMem

/-!
# Stage S7: `pshufd xmm, m128, imm8` at the immediate's length (model side)

`pshufd_mem_run_k`: `pshufd_mem_run` (`Model/Forms/Sse/ArithMem.lean`) without its no-rip
hypothesis and with the effective address at the model's immediate count `1#3`, which is what
the handler computes. With a rip-relative operand the address then depends on that count (the
end of the instruction, after the immediate); the base-register forms rewrote it to `0#3`
(`effective_addr_imm`), this one keeps it.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Simd

namespace KrakenRefinement.Model.Sse

variable [SailChoice]

theorem pshufd_mem_run_k {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L n : Nat) (hn : n ≤ 4) (hLn : L + n + 1 ≤ 15)
    (hc : ∀ k ≤ L + n + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = 0) (hseg : _get_prefixes_seg pf = 0)
    {rex modrm sib ib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 L).setWidth 48) rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 1#3).run σ = .ok (ea, (n : Int)) σ)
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
