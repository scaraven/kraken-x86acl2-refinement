import KrakenRefinement.Model.Forms.NarrowMem.Movzx

/-!
# Address size 32 (the `67` prefix), model side: the shared library (EXTEND-ABC §3.4, B-3)

With the address-size prefix `67` in 64-bit mode the model decodes the same ModRM/SIB bytes and
computes the same 64-bit sum `base + (index << scale) + disp` as at address size 64; only the last
step differs: the sum is truncated to 32 bits and zero-extended (`x86_effective_addr_32_64`,
`p4 = true`). Every lemma here is stated for any opcode and any handler, so that the address-32
forms (stage E5, `Model/Forms/Addr32/`) and the address-32 string forms (stage E6) share them.

**Prefix scan** (`67` always comes first in the encoder's output, `Enc.memMod`/`Enc.stringOp`):
* `pfA op n`, `pfA66 op n`: the prefix vectors after `67 [REX] op` and `67 66 [REX] op`, with
  their fields (`pfA_adr`, ..., `pfA66_opr`);
* `get_prefixes_67_run`: one scan step over a `67` byte, for any prefix vector so far (E6
  composes it with the `F3`/`66` steps);
* `pre67_run`, `pre67_rex_run`, `pre67_66_run`, `pre67_66_rex_run`: the whole scans.

**Decode after the scan** (`adr = 67`; the model's 16-bit-addressing test is false at address
size 4, so the SIB decision is the same as at size 8):
* `select_address_size_67`: `select_address_size` is 4;
* `fde_pre67_modrm_run`, `fde_pre67_modrm_sib_run`, `fde_pre67_plain_run`: up to
  `one_byte_opcode_execute` (the `adr = 0` lemmas of `Model/Forms/NarrowMem/Decode.lean` with
  `adr = 67`);
* `twobyte67_modrm_run`, `twobyte67_modrm_sib_run`: the two-byte stage after `0F`.

**Operands at address size 4:**
* `effaddr_p4_run`: an `x86_effective_addr` run at `p4 = false` (every lemma of the address-64
  library produces one) gives the run at `p4 = true`, with the address truncated to 32 bits and
  zero-extended; displacement length and state are unchanged;
* `select_segment_register_pf67`: `select_segment_register` under a prefix vector with `adr = 67`
  and no segment override, the same value as at `adr = 0`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NopAlign KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Addr32

/-- The prefix vector after `67 [REX] op`: `adr = 67`, opcode `op`, `n` bytes scanned. -/
def pfA (op : BitVec 8) (n : BitVec 4) : BitVec 52 :=
  _update_prefixes_num (_update_prefixes_nxt (_update_prefixes_adr 0#52 0x67#8) op) n

/-- The prefix vector after `67 66 [REX] op`: `adr = 67`, `opr = 66`. -/
def pfA66 (op : BitVec 8) (n : BitVec 4) : BitVec 52 :=
  _update_prefixes_num
    (_update_prefixes_nxt (_update_prefixes_opr (_update_prefixes_adr 0#52 0x67#8) 0x66#8) op) n

macro "pfA_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [pfA, pfA66, _get_prefixes_lck, _get_prefixes_num, _get_prefixes_nxt, _get_prefixes_adr,
    _get_prefixes_seg, _get_prefixes_opr, _get_prefixes_rep, _update_prefixes_num,
    _update_prefixes_nxt, _update_prefixes_opr, _update_prefixes_adr, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb]
  try (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega)))

theorem pfA_lck (op n) : _get_prefixes_lck (pfA op n) = 0 := by pfA_field
theorem pfA_num (op n) : _get_prefixes_num (pfA op n) = n := by pfA_field
theorem pfA_nxt (op n) : _get_prefixes_nxt (pfA op n) = op := by pfA_field
theorem pfA_adr (op n) : _get_prefixes_adr (pfA op n) = 0x67#8 := by pfA_field
theorem pfA_seg (op n) : _get_prefixes_seg (pfA op n) = 0 := by pfA_field
theorem pfA_opr (op n) : _get_prefixes_opr (pfA op n) = 0 := by pfA_field
theorem pfA_rep (op n) : _get_prefixes_rep (pfA op n) = 0 := by pfA_field

theorem pfA66_lck (op n) : _get_prefixes_lck (pfA66 op n) = 0 := by pfA_field
theorem pfA66_num (op n) : _get_prefixes_num (pfA66 op n) = n := by pfA_field
theorem pfA66_nxt (op n) : _get_prefixes_nxt (pfA66 op n) = op := by pfA_field
theorem pfA66_adr (op n) : _get_prefixes_adr (pfA66 op n) = 0x67#8 := by pfA_field
theorem pfA66_seg (op n) : _get_prefixes_seg (pfA66 op n) = 0 := by pfA_field
theorem pfA66_opr (op n) : _get_prefixes_opr (pfA66 op n) = 0x66#8 := by pfA_field
theorem pfA66_rep (op n) : _get_prefixes_rep (pfA66 op n) = 0 := by pfA_field

variable [SailChoice]

/-! ## The prefix scan -/

/-- An address-size prefix `67` at `x`: record it in `adr`, reset the REX byte, continue. -/
theorem get_prefixes_67_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : Canonical x)
    (hx1 : Canonical (x + 1#64)) (hb : σ.mem[memKey x]? = some 0x67#8)
    (fuel : Int) (hf : 0 < fuel) (cnt : Nat) (hc1 : 0 < cnt) (hc2 : cnt ≤ 15)
    (pf : BitVec 52) (rex : BitVec 8) :
    (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
      (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48)
        (_update_prefixes_adr pf 0x67#8) 0#8 (cnt - 1)).run σ := by
  have hf' : (fuel ≤b 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have hc' : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hcode : get_one_byte_prefix_array_code 0x67#8 = 4 := by decide
  rw [get_prefixes_fuel.eq_1]
  simp only [hf', hc', Bool.false_eq_true, ↓reduceIte, run_bind, rme08_fetch_run h hrip x hb,
    hcode, add_to_iptr_run σ 1 hx (by decide) hx1,
    check_range_run 0 15 ((cnt : Int) - 1) (by omega) (by omega)]
  rw [show ((cnt : Int) - 1).toNat = cnt - 1 by omega]
  cases (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48)
    (_update_prefixes_adr pf 0x67#8) 0#8 (cnt - 1)).run σ <;> rfl

theorem pre67_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pfA op 1#4, 0#8) σ := by
  rw [get_prefixes, get_prefixes_67_run h hrip (canonical_of_offsets hc) (hc 1 (by omega)) hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb1 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre67_rex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some rex)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pfA op 2#4, rex) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [get_prefixes, get_prefixes_67_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_rex_run h hrip hc1 hc2 hb1 hr1 hr2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb2 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre67_66_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x66#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfA66 op 2#4, 0#8) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [get_prefixes, get_prefixes_67_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_66_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb2 hcode hnrex _ (by decide) _ (by decide)]
  rfl

theorem pre67_66_rex_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex op : BitVec 8} (hb0 : σ.mem[memKey pc]? = some 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x66#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some rex)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some op)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false) :
    (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfA66 op 3#4, rex) σ := by
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  have hc3 := hc 3 (by omega)
  rw [show pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 by bv_omega] at hc2 hb2
  rw [show pc + BitVec.ofNat 64 3 = pc + 1#64 + 1#64 + 1#64 by bv_omega] at hc3 hb3
  rw [get_prefixes, get_prefixes_67_run h hrip (canonical_of_offsets hc) hc1 hb0
      1024 (by decide) 15 (by decide) (by decide),
    get_prefixes_66_run h hrip hc1 hc2 hb1 _ (by decide) _ (by decide) (by decide),
    get_prefixes_rex_run h hrip hc2 hc3 hb2 hr1 hr2 _ (by decide) _ (by decide) (by decide),
    get_prefixes_opcode_run h hrip hb3 hcode hnrex _ (by decide) _ (by decide)]
  rfl

/-! ## Decode after the scan -/

theorem select_address_size_67 {pf : BitVec 52} (hadr : _get_prefixes_adr pf = 0x67#8)
    (σ : XState) : (select_address_size .Mode_64bit (some pf)).run σ = .ok 4 σ := by
  simp [select_address_size, hadr, in_64bit_mode]

/-- After the prefix scan `hpre` (`p` bytes, `adr = 67`): opcode `op` at `pc + p`, ModRM at
`pc + p + 1`, no SIB. -/
theorem fde_pre67_modrm_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p + 2 ≤ 15)
    (hc : ∀ k ≤ p + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {rex op modrm : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = op)
    (hadr : _get_prefixes_adr pf = 0x67#8)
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
theorem fde_pre67_modrm_sib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p + 3 ≤ 15)
    (hc : ∀ k ≤ p + 3, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {rex op modrm sib : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = op)
    (hadr : _get_prefixes_adr pf = 0x67#8)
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
  simp only [in_64bit_mode, BitVec.reduceBEq, ↓reduceIte, run_pure,
    Int.reduceBEq, hs, show p + 1 + 1 = p + 2 by omega]
  simp only [run_bind, rme08_fetch_run h hrip _ hb2,
    add_to_iptr_off σ pc (p + 2) 1 (hc (p + 2) (by omega)) (by decide) (hc (p + 3) (by omega)),
    show p + 2 + 1 = p + 3 by omega, run_pure]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
    ((pc + BitVec.ofNat 64 (p + 3)).setWidth 48) pf rex op modrm sib).run σ <;> rfl

/-- After the prefix scan `hpre` (`p` bytes, `adr = 67`): an opcode `op` without ModRM at
`pc + p` (`0F`, or a string opcode). -/
theorem fde_pre67_plain_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p < 15)
    (hc : ∀ k ≤ p + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {rex op : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = op)
    (hadr : _get_prefixes_adr pf = 0x67#8)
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

/-- The two-byte stage under `adr = 67`: second opcode `op` at `pc + T`, ModRM at `pc + T + 1`,
no SIB. -/
theorem twobyte67_modrm_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 2, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {rex op modrm : BitVec 8}
    (hadr : _get_prefixes_adr pf = 0x67#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 (T + 1))]? = some modrm)
    (hmp : two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) op = true)
    (hcr : (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = false)
    (hns : x86_decode_sib_p modrm false = false) (sr : BitVec 48) :
    (two_byte_opcode_decode_and_execute .Mode_64bit sr
        ((pc + BitVec.ofNat 64 T).setWidth 48) pf rex 0x0F#8).run σ =
      (two_byte_opcode_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 2)).setWidth 48) pf
        (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) rex op modrm
        0#8).run σ := by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  have hcT2 : Canonical (pc + BitVec.ofNat 64 (T + 2)) := hc (T + 2) (by omega)
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp, ↓reduceIte, run_pure,
    rme08_fetch_run h hrip _ hb2, add_to_iptr_off σ pc (T + 1) 1 hcT1 (by decide) hcT2,
    Bool.true_and, select_address_size, hadr, in_64bit_mode, BitVec.reduceBEq,
    Bool.false_eq_true, Int.reduceBEq, Mk_modr_m, Mk_sib, hcr, hns, show T + 1 + 1 = T + 2 by omega]

/-- The two-byte stage under `adr = 67` with a SIB byte at `pc + T + 2`. -/
theorem twobyte67_modrm_sib_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 3, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    {rex op modrm sib : BitVec 8}
    (hadr : _get_prefixes_adr pf = 0x67#8)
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
        (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) rex op modrm
        sib).run σ := by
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

/-! ## Operands at address size 4 -/

omit [SailChoice] in
theorem bits_of_int_32_eq (x : Int) :
    Sail.BitVec.zeroExtend (bits_of_int x 32) 64 =
      ((bits_of_int x 64).setWidth 32).setWidth 64 := by
  rw [bits_of_int_eq, bits_of_int_eq]
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend, BitVec.toNat_ofInt]
  omega

/-- The effective address at address size 4 from the one at address size 8: the same 64-bit sum,
truncated to 32 bits and zero-extended; the displacement length and the state are the same. -/
theorem effaddr_p4_run {σ σ' : XState} {tr : BitVec 48} {rex : BitVec 8} {rm : BitVec 3}
    {md : BitVec 2} {sib : BitVec 8} {k : BitVec 3} {ea : BitVec 64} {n : Int}
    (h : (x86_effective_addr .Mode_64bit false tr rex rm md sib k).run σ = .ok (ea, n) σ') :
    (x86_effective_addr .Mode_64bit true tr rex rm md sib k).run σ =
      .ok ((ea.setWidth 32).setWidth 64, n) σ' := by
  unfold x86_effective_addr x86_effective_addr_32_64 at *
  simp only [run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure, Int.reduceBEq,
    Bool.false_eq_true] at h ⊢
  revert h
  split
  · intro h
    injection h with h1 h3
    injection h1 with h2 h4
    subst h2 h3 h4
    rw [bits_of_int_32_eq]
  · intro h; cases h

/-- `select_segment_register` under a prefix vector with `adr = 67` and no segment override: the
same value as at `adr = 0` (the address size matters to it only when it is 2). -/
theorem select_segment_register_pf67 {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0x67#8) (md : BitVec 2) (rm : BitVec 3) (sib : BitVec 8)
    (σ : XState) :
    (select_segment_register .Mode_64bit pf md rm sib).run σ =
      .ok (if ((md == 1#2 || md == 2#2) && rm == 5#3 ||
          (!md == 3#2 && (rm == 4#3 && _get_sib_base sib == 4#3) ||
            (md == 1#2 || md == 2#2) && (rm == 4#3 && _get_sib_base sib == 5#3))) = true
        then 2 else 3) σ := by
  simp only [select_segment_register, hseg, select_address_size, hadr, in_64bit_mode,
    eq_bits_nat]
  simp +decide only [↓reduceIte, run_bind, run_pure]
  split <;> rfl

end KrakenRefinement.Model.Addr32
