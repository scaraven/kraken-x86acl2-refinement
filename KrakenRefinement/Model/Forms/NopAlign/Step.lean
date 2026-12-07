import KrakenRefinement.Model.Forms.NopAlign.Decode
import KrakenRefinement.Model.Forms.MovDisp0

/-!
# B6 `NopAlign`, model side: the two NOP opcodes

* `90` (with or without `66`): the model's `x86_xchg` with opcode `90` and REX.B clear only
  writes `rip` (`nop90_exec_run`);
* `0F 1F /0` with a memory ModRM: the two-byte decode, the dispatch to `x86_two_byte_nop`, which
  computes the effective address (reads the base and index registers and the displacement
  bytes, accesses no memory) and writes `rip` (`nop0F1F_exec_run`, `nop0F1F_sib_exec_run`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.NopAlign

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_90 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0x90#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_xchg pm sr tr pf rex 0x90#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_1F (pm sr tr pf mp rex modrm sib) :
    two_byte_opcode_execute pm sr tr pf mp rex 0x1F#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_two_byte_nop pm sr tr pf rex 0x1F#8 modrm sib) := by
  rfl

/-- `90` after decode (no REX): only `rip` moves, to `temp_rip`. -/
theorem nop90_exec_run {σ : XState} (h : UserMode64 σ) (sr : BitVec 48) {x : BitVec 64}
    (hx : Canonical x) {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0#8) :
    (one_byte_opcode_execute .Mode_64bit sr (x.setWidth 48) pf 0#8 0x90#8 0#8 0#8).run σ =
      .ok () { σ with regs := σ.regs.insert .rip x } := by
  simp only [dispatch_90, hlck, x86_xchg, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  simp +decide only [↓reduceIte]
  exact write_iptr_run hx h.log_register_writes

/-- The handler `x86_two_byte_nop` for a memory ModRM, `temp_rip` at `pc + T` (after ModRM and
SIB): the effective-address run `hea` consumes `d` displacement bytes, then only `rip` moves. -/
theorem nop1F_tail_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (T d : Nat)
    (hT : T + d ≤ 15) (hd : d < 8) (hc0 : Canonical pc) (hcT : Canonical (pc + BitVec.ofNat 64 T))
    (hcd : Canonical (pc + BitVec.ofNat 64 (T + d))) {pf : BitVec 52} {mp modrm sib : BitVec 8}
    (hlck : _get_prefixes_lck pf = 0#8) (hadr : _get_prefixes_adr pf = 0#8)
    (hmod : (_get_modr_m_mod modrm == 3#2) = false) {a : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 T).setWidth 48) 0#8
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (a, (d : Int)) σ) :
    (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 T).setWidth 48)
        pf mp 0#8 0x1F#8 modrm sib).run σ =
      .ok () { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (T + d)) } := by
  simp only [dispatch_1F, hlck, x86_two_byte_nop, run_bind, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, hadr, hmod, hea, zeroExtend_bits_of_int_3 hd,
    add_to_iptr_off σ pc T d hcT (by omega) hcd, check_instruction_length_ok (T + d) hT hc0 hcd,
    is_some]
  exact write_iptr_run hcd h.log_register_writes

/-- `0F 1F` with a ModRM byte that has no SIB, `1F` at `pc + L`: the two-byte decode and the
handler (`nop1F_tail_run`). -/
theorem nop0F1F_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hL : L + 2 + d ≤ 15) (hd : d < 8)
    (hc : ∀ k ≤ L + 2 + d, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {modrm : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some 0x1F#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hlck : _get_prefixes_lck pf = 0#8) (hadr : _get_prefixes_adr pf = 0#8)
    (hmp : two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit 0x1F#8 pf) 0x1F#8 = true)
    (hmod : (_get_modr_m_mod modrm == 3#2) = false) (hns : x86_decode_sib_p modrm false = false)
    {a : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (L + 2)).setWidth 48) 0#8
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) 0#8 0#3).run σ = .ok (a, (d : Int)) σ) :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf 0#8 0x0F#8).run σ =
      .ok () { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + 2 + d)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, hadr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hns, show L + 1 + 1 = L + 2 by omega,
    Bool.or_self]
  exact nop1F_tail_run h (L + 2) d hL hd hc0 hcL2 (hc _ (Nat.le_refl _)) hlck hadr hmod hea

/-- `0F 1F` with a ModRM byte that selects a SIB byte, `1F` at `pc + L`. -/
theorem nop0F1F_sib_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (L d : Nat) (hL : L + 3 + d ≤ 15) (hd : d < 8)
    (hc : ∀ k ≤ L + 3 + d, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {modrm sib : BitVec 8}
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 L)]? = some 0x1F#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 1))]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (L + 2))]? = some sib)
    (hlck : _get_prefixes_lck pf = 0#8) (hadr : _get_prefixes_adr pf = 0#8)
    (hmp : two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit 0x1F#8 pf) 0x1F#8 = true)
    (hmod : (_get_modr_m_mod modrm == 3#2) = false) (hs : x86_decode_sib_p modrm false = true)
    {a : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 (L + 3)).setWidth 48) 0#8
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (a, (d : Int)) σ) :
    (two_byte_opcode_decode_and_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 L).setWidth 48) pf 0#8 0x0F#8).run σ =
      .ok () { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (L + 3 + d)) } := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (by omega)
  have hcL1 : Canonical (pc + BitVec.ofNat 64 (L + 1)) := hc (L + 1) (by omega)
  have hcL2 : Canonical (pc + BitVec.ofNat 64 (L + 2)) := hc (L + 2) (by omega)
  have hcL3 : Canonical (pc + BitVec.ofNat 64 (L + 3)) := hc (L + 3) (by omega)
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc L 1 hcL (by decide) hcL1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (L + 1) 1 hcL1 (by decide) hcL2,
    Bool.true_and, select_address_size, hadr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hs, show L + 1 + 1 = L + 2 by omega,
    Bool.or_self, rme08_fetch_run h hrip _ hb3, add_to_iptr_off σ pc (L + 2) 1 hcL2 (by decide) hcL3,
    show L + 2 + 1 = L + 3 by omega]
  exact nop1F_tail_run h (L + 3) d hL hd hc0 hcL3 (hc _ (Nat.le_refl _)) hlck hadr hmod hea

end KrakenRefinement.Model.NopAlign
