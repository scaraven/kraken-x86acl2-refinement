import KrakenRefinement.Model.Forms.NopAlign.Prefix
import KrakenRefinement.Model.Lib.MovLoad32

/-!
# B4 `NarrowMem`, model side: decode after a prefix scan of any length

The B4 forms start with no prefix, a REX byte, `66`, or `66` and a REX byte, then a one-byte
opcode (or `0F` and a second opcode byte), a ModRM byte and possibly a SIB byte. The prefix scan
is a hypothesis (`hpre`, giving the prefix vector `pf` and the REX value), so one decode lemma
serves every prefix string:

* `pre_none_run`, `pre_rex_run`, `pre_66_rex_run`: the scans (the `66` scan is B6's `pre1_run`,
  with the prefix vector `pf66 op n`);
* `pf66_*`: the fields of `pf66`;
* `fde_pre_modrm_run`, `fde_pre_modrm_sib_run`: opcode, ModRM, no SIB / SIB, after the scan;
* `fde_pre_plain_run`: an opcode without ModRM (`0F`) after the scan;
* `twobyte_modrm_run`, `twobyte_modrm_sib_run`: the two-byte stage after `0F`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NopAlign

namespace KrakenRefinement.Model.NarrowMem

macro "pf66_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [pf66, _get_prefixes_lck, _get_prefixes_num, _get_prefixes_nxt, _get_prefixes_adr,
    _get_prefixes_seg, _get_prefixes_opr, _get_prefixes_rep, _update_prefixes_num,
    _update_prefixes_nxt, _update_prefixes_opr, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb]
  try (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega)))

theorem pf66_lck (op n) : _get_prefixes_lck (pf66 op n) = 0 := by pf66_field
theorem pf66_num (op n) : _get_prefixes_num (pf66 op n) = n := by pf66_field
theorem pf66_nxt (op n) : _get_prefixes_nxt (pf66 op n) = op := by pf66_field
theorem pf66_adr (op n) : _get_prefixes_adr (pf66 op n) = 0 := by pf66_field
theorem pf66_seg (op n) : _get_prefixes_seg (pf66 op n) = 0 := by pf66_field
theorem pf66_opr (op n) : _get_prefixes_opr (pf66 op n) = 0x66#8 := by pf66_field
theorem pf66_rep (op n) : _get_prefixes_rep (pf66 op n) = 0 := by pf66_field

variable [SailChoice]

theorem pre_none_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pfOf op 0#4, 0#8) σ := by
  rw [get_prefixes, get_prefixes_opcode_run h hrip hb0 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre_rex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pfOf op 1#4, rex) σ := by
  rw [get_prefixes,
      get_prefixes_rex_run h hrip (canonical_of_offsets hc) (by simpa using hc 1 (by omega)) hb0
        hr1 hr2 1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_opcode_run h hrip (by simpa using hb1) hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre_66_rex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x66#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some rex)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf66 op 2#4, rex) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [get_prefixes, get_prefixes_66_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_rex_run h hrip hc1 hc2 hb1 hr1 hr2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb2 hcode hnrex _ (by decide) _ (by decide)]
  rfl

/-- After the prefix scan `hpre` (`p` bytes): opcode `op` at `pc + p`, ModRM at `pc + p + 1`, no
SIB. -/
theorem fde_pre_modrm_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p + 2 ≤ 15)
    (hc : ∀ k ≤ p + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {rex op modrm : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = op)
    (hadr : _get_prefixes_adr pf = 0#8)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 1))]? = some modrm)
    (hns : x86_decode_sib_p modrm false = false) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (p + 2)).setWidth 48) pf rex op modrm 0#8).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, hnum, hnxt]
  rw [show (1 + BitVec.toNatInt (BitVec.ofNat 4 p) : Int) = ((p + 1 : Nat) : Int) by
      simp [BitVec.toNatInt, Nat.mod_eq_of_lt (show p < 2 ^ 4 by omega)]; omega,
    bits_of_int_natCast, add_to_iptr_run σ (p + 1) hc0 (by omega) (hc (p + 1) (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and,
    Bool.or_self, run_pure, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc (p + 1) 1 (hc (p + 1) (by omega)) (by decide) (hc (p + 2) (by omega)),
    select_address_size, hadr, Mk_modr_m, Mk_sib, Bool.true_and]
  simp only [in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    Int.reduceBEq, hns, show p + 1 + 1 = p + 2 by omega]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
    ((pc + BitVec.ofNat 64 (p + 2)).setWidth 48) pf rex op modrm 0#8).run σ <;> rfl

/-- The same with a SIB byte at `pc + p + 2`. -/
theorem fde_pre_modrm_sib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p + 3 ≤ 15)
    (hc : ∀ k ≤ p + 3, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {rex op modrm sib : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = op)
    (hadr : _get_prefixes_adr pf = 0#8)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 1))]? = some modrm)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 2))]? = some sib)
    (hs : x86_decode_sib_p modrm false = true) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (p + 3)).setWidth 48) pf rex op modrm sib).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, hnum, hnxt]
  rw [show (1 + BitVec.toNatInt (BitVec.ofNat 4 p) : Int) = ((p + 1 : Nat) : Int) by
      simp [BitVec.toNatInt, Nat.mod_eq_of_lt (show p < 2 ^ 4 by omega)]; omega,
    bits_of_int_natCast, add_to_iptr_run σ (p + 1) hc0 (by omega) (hc (p + 1) (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and,
    Bool.or_self, run_pure, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc (p + 1) 1 (hc (p + 1) (by omega)) (by decide) (hc (p + 2) (by omega)),
    select_address_size, hadr, Mk_modr_m, Mk_sib, Bool.true_and]
  simp only [in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    Int.reduceBEq, hs, show p + 1 + 1 = p + 2 by omega]
  simp only [run_bind, rme08_fetch_run h hrip _ hb2,
    add_to_iptr_off σ pc (p + 2) 1 (hc (p + 2) (by omega)) (by decide) (hc (p + 3) (by omega)),
    show p + 2 + 1 = p + 3 by omega, run_pure]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
    ((pc + BitVec.ofNat 64 (p + 3)).setWidth 48) pf rex op modrm sib).run σ <;> rfl

/-- After the prefix scan `hpre` (`p` bytes): an opcode `op` without ModRM at `pc + p`. -/
theorem fde_pre_plain_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p < 15)
    (hc : ∀ k ≤ p + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {rex op : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = op)
    (hadr : _get_prefixes_adr pf = 0#8)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = false) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (p + 1)).setWidth 48) pf rex op 0#8 0#8).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, hnum, hnxt]
  rw [show (1 + BitVec.toNatInt (BitVec.ofNat 4 p) : Int) = ((p + 1 : Nat) : Int) by
      simp [BitVec.toNatInt, Nat.mod_eq_of_lt (show p < 2 ^ 4 by omega)]; omega,
    bits_of_int_natCast, add_to_iptr_run σ (p + 1) hc0 (by omega) (hc (p + 1) (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and,
    run_pure, Mk_modr_m, Mk_sib]
  simp only [select_address_size, hadr, in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, run_pure]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
    ((pc + BitVec.ofNat 64 (p + 1)).setWidth 48) pf rex op 0#8 0#8).run σ <;> rfl

/-- The two-byte stage: second opcode `op` at `pc + T`, ModRM at `pc + T + 1`, no SIB. -/
theorem twobyte_modrm_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {rex op modrm : BitVec 8}
    (hadr : _get_prefixes_adr pf = 0#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some modrm)
    (hmp : two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) op = true)
    (hcr : (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = false)
    (hns : x86_decode_sib_p modrm false = false) (sr : BitVec 48) :
    (two_byte_opcode_decode_and_execute .Mode_64bit sr
        ((pc + BitVec.ofNat 64 T).setWidth 48) pf rex 0x0F#8).run σ =
      (two_byte_opcode_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 2)).setWidth 48) pf
        (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) rex op modrm 0#8).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2,
    Bool.true_and, select_address_size, hadr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hcr, hns, show T + 1 + 1 = T + 2 by omega]

/-- The two-byte stage with a SIB byte at `pc + T + 2`. -/
theorem twobyte_modrm_sib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 3, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {rex op modrm sib : BitVec 8}
    (hadr : _get_prefixes_adr pf = 0#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some modrm)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 2))]? = some sib)
    (hmp : two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) op = true)
    (hcr : (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = false)
    (hs : x86_decode_sib_p modrm false = true) (sr : BitVec 48) :
    (two_byte_opcode_decode_and_execute .Mode_64bit sr
        ((pc + BitVec.ofNat 64 T).setWidth 48) pf rex 0x0F#8).run σ =
      (two_byte_opcode_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 3)).setWidth 48) pf
        (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) rex op modrm sib).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  have hcT3 : Canonical (pc + BitVec.ofNat 64 (T + 3)) := hc (T + 3) (by omega)
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2,
    Bool.true_and, select_address_size, hadr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hcr, hs, show T + 1 + 1 = T + 2 by omega,
    rme08_fetch_run h hrip _ hb3,
    add_to_iptr_off σ pc (T + 2) 1 hcT2 (by decide) hcT3, show T + 2 + 1 = T + 3 by omega]

end KrakenRefinement.Model.NarrowMem
