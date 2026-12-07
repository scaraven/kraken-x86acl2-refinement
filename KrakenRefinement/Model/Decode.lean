import KrakenRefinement.Model.Fetch

/-!
# Decoding up to the opcode dispatch (DESIGN §6.3, strategy point 3)

`x86_fetch_decode_execute` on the pilot byte patterns reduces to `one_byte_opcode_execute` with
the decoded prefix vector `pfOf op n`, REX byte, opcode, ModRM and SIB. ModRM and REX stay
symbolic. The prefix-vector field lemmas are proved bitwise once.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

/-- The prefix vector after a scan that found no legacy prefix: opcode `op`, `n` bytes scanned. -/
def pfOf (op : BitVec 8) (n : BitVec 4) : BitVec 52 := _update_prefixes_num
    (_update_prefixes_nxt 0 op) n

macro "pf_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [pfOf, _get_prefixes_lck, _get_prefixes_num, _get_prefixes_nxt, _get_prefixes_adr,
    _get_prefixes_seg, _get_prefixes_opr, _get_prefixes_rep, _update_prefixes_num,
    _update_prefixes_nxt, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    Sail.BitVec.extractLsb]
  try (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega)))

theorem pfOf_lck (op n) : _get_prefixes_lck (pfOf op n) = 0 := by pf_field
theorem pfOf_num (op n) : _get_prefixes_num (pfOf op n) = n := by pf_field
theorem pfOf_nxt (op n) : _get_prefixes_nxt (pfOf op n) = op := by pf_field
theorem pfOf_adr (op n) : _get_prefixes_adr (pfOf op n) = 0 := by pf_field
theorem pfOf_seg (op n) : _get_prefixes_seg (pfOf op n) = 0 := by pf_field
theorem pfOf_opr (op n) : _get_prefixes_opr (pfOf op n) = 0 := by pf_field
theorem pfOf_rep (op n) : _get_prefixes_rep (pfOf op n) = 0 := by pf_field

variable [SailChoice]

theorem add_to_iptr_off (σ : XState) (pc : BitVec 64) (k d : Nat)
    (hk : Canonical (pc + BitVec.ofNat 64 k)) (hd : d < 2 ^ 47)
    (hkd : Canonical (pc + BitVec.ofNat 64 (k + d))) :
    (add_to_iptr .Mode_64bit ((pc + BitVec.ofNat 64 k).setWidth 48) (BitVec.ofNat 48 d)).run σ =
      .ok ((pc + BitVec.ofNat 64 (k + d)).setWidth 48) σ := by
  have e : pc + BitVec.ofNat 64 (k + d) = pc + BitVec.ofNat 64 k + BitVec.ofNat 64 d := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [e] at hkd ⊢
  exact add_to_iptr_run σ d hk hd hkd

omit [SailChoice] in
theorem bits_of_int_natCast (n w : Nat) : bits_of_int (n : Int) w = BitVec.ofNat w n := by
  rw [bits_of_int_eq]; simp

omit [SailChoice] in
theorem zeroExtend_bits_of_int_3 {n : Nat} (hn : n < 8) :
    Sail.BitVec.zeroExtend (bits_of_int (n : Int) 3) 48 = BitVec.ofNat 48 n := by
  rw [bits_of_int_natCast]; apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]; omega

/-- REX, opcode, ModRM, no SIB. -/
theorem fde_rex_modrm_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k))
    {rex op modrm : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some rex)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some op)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some modrm)
    (hr1 : 0x40 ≤ rex.toNat) (hr2 : rex.toNat ≤ 0x4F)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = true)
    (hns : x86_decode_sib_p modrm false = false) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 3).setWidth 48)
        (pfOf op 1#4) rex op modrm 0#8).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfOf op 1#4, rex) σ := by
    rw [get_prefixes,
        get_prefixes_rex_run h hrip hc0 (by simpa using hc 1 (by omega)) hb0 hr1 hr2 1024
            (by decide) 15 (by decide) (by decide),
      get_prefixes_opcode_run h hrip hb1 hcode hnrex _ (by decide) _ (by decide)]
    rfl
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, pfOf_num,
    pfOf_nxt]
  rw [show (1 + BitVec.toNatInt (1#4) : Int) = ((2 : Nat) : Int) by decide, bits_of_int_natCast,
    add_to_iptr_run σ 2 hc0 (by decide) (hc 2 (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and,
      Bool.or_self,
    run_pure, rme08_fetch_run h hrip (pc + BitVec.ofNat 64 2) hb2,
    add_to_iptr_off σ pc 2 1 (hc 2 (by omega)) (by decide) (hc 3 (by omega)), Nat.reduceAdd,
    select_address_size, pfOf_adr, Mk_modr_m, Mk_sib, Bool.true_and]
  simp only [in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, run_pure,
    Int.reduceBEq, hns]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + 3#64).setWidth 48)
    (pfOf op 1#4) rex op modrm 0#8).run σ <;> rfl


/-- One opcode byte, no prefix, no ModRM. -/
theorem fde_plain_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8}
    (hb0 : σ.mem[memKey pc]? = some op)
    (hcode : get_one_byte_prefix_array_code op = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = false) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 1).setWidth 48)
        (pfOf op 0#4) 0#8 op 0#8 0#8).run σ := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfOf op 0#4, 0#8) σ := by
    rw [get_prefixes, get_prefixes_opcode_run h hrip hb0 hcode hnrex _ (by decide) _ (by decide)]
    rfl
  simp only [x86_fetch_decode_execute, run_bind, ms_run h, fault_run h, readReg_run h.app_view,
    readReg_run h.inhibit, x86_operation_mode_run h, read_iptr, read_rip_run hrip, in_64bit_mode,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, run_pure, hpre, Mk_prefixes, pfOf_num,
    pfOf_nxt]
  rw [show (1 + BitVec.toNatInt (0#4) : Int) = ((1 : Nat) : Int) by decide, bits_of_int_natCast,
    add_to_iptr_run σ 1 hc0 (by decide) (hc 1 (by omega))]
  simp only [run_bind, hvex, hevex, Bool.false_eq_true, ↓reduceIte, hmp, Bool.false_and,
    run_pure, Mk_modr_m, Mk_sib]
  simp only [select_address_size, pfOf_adr, in_64bit_mode, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, run_pure]
  cases (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + 1#64).setWidth 48)
    (pfOf op 0#4) 0#8 op 0#8 0#8).run σ <;> rfl

end KrakenRefinement.Model
