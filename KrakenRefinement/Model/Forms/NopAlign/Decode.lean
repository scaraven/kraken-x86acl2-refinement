import KrakenRefinement.Model.Lib.Push

/-!
# B6 `NopAlign`, model side: legacy prefixes `66` and `2E` before a one-byte opcode

The NOPs the encoder emits (`Enc.nop1`) start with zero to three legacy prefixes: `66`
(operand size, prefix group 3) and `2E` (CS override, group 2, which the model ignores in
64-bit mode). `get_prefixes_66_run` and `get_prefixes_2E_run` are the prefix-scan steps;
`fde_legacy_plain_run` is the decode up to the one-byte dispatch for an opcode without ModRM
after any prefix scan whose result is given.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.NopAlign

variable [SailChoice]

/-- An operand-size prefix `66` at `x`: record it in `opr`, reset the REX byte, continue. -/
theorem get_prefixes_66_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : Canonical x)
    (hx1 : Canonical (x + 1#64)) (hb : σ.mem[memKey x]? = some 0x66#8)
    (fuel : Int) (hf : 0 < fuel) (cnt : Nat) (hc1 : 0 < cnt) (hc2 : cnt ≤ 15)
    (pf : BitVec 52) (rex : BitVec 8) :
    (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
      (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48)
        (_update_prefixes_opr pf 0x66#8) 0#8 (cnt - 1)).run σ := by
  have hf' : (fuel ≤b 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have hc' : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hcode : get_one_byte_prefix_array_code 0x66#8 = 3 := by decide
  rw [get_prefixes_fuel.eq_1]
  simp only [hf', hc', Bool.false_eq_true, ↓reduceIte, run_bind, rme08_fetch_run h hrip x hb,
    hcode, add_to_iptr_run σ 1 hx (by decide) hx1,
    check_range_run 0 15 ((cnt : Int) - 1) (by omega) (by omega)]
  rw [show ((cnt : Int) - 1).toNat = cnt - 1 by omega]
  cases (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48)
    (_update_prefixes_opr pf 0x66#8) 0#8 (cnt - 1)).run σ <;> rfl

/-- A CS override `2E` at `x`: ignored in 64-bit mode (the prefix vector is unchanged), the REX
byte is reset, continue. -/
theorem get_prefixes_2E_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : Canonical x)
    (hx1 : Canonical (x + 1#64)) (hb : σ.mem[memKey x]? = some 0x2E#8)
    (fuel : Int) (hf : 0 < fuel) (cnt : Nat) (hc1 : 0 < cnt) (hc2 : cnt ≤ 15)
    (pf : BitVec 52) (rex : BitVec 8) :
    (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
      (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48) pf 0#8
        (cnt - 1)).run σ := by
  have hf' : (fuel ≤b 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have hc' : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hcode : get_one_byte_prefix_array_code 0x2E#8 = 2 := by decide
  rw [get_prefixes_fuel.eq_1]
  simp only [hf', hc', Bool.false_eq_true, ↓reduceIte, run_bind, rme08_fetch_run h hrip x hb,
    hcode, add_to_iptr_run σ 1 hx (by decide) hx1, in_64bit_mode, BitVec.reduceBEq,
    Bool.or_self, Bool.and_false, Bool.not_true, Bool.or_false,
    check_range_run 0 15 ((cnt : Int) - 1) (by omega) (by omega)]
  rw [show ((cnt : Int) - 1).toNat = cnt - 1 by omega]
  cases (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48) pf 0#8
    (cnt - 1)).run σ <;> rfl

/-- Decode of `p` prefix bytes (scanned by `hpre` into `pf`, REX byte cleared) and a one-byte
opcode `op` without ModRM at `pc + p`: the step is the opcode's execution with `temp_rip` at
`pc + p + 1`. -/
theorem fde_legacy_plain_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (p : Nat) (hp : p < 15)
    (hc : ∀ k ≤ p + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {op : BitVec 8}
    (hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, 0#8) σ)
    (hnum : _get_prefixes_num pf = BitVec.ofNat 4 p) (hnxt : _get_prefixes_nxt pf = op)
    (hadr : _get_prefixes_adr pf = 0#8)
    (hvex : (op == 0xC5#8 || op == 0xC4#8) = false) (hevex : (op == 0x62#8) = false)
    (hmp : one_byte_opcode_modr_m_p .Mode_64bit op = false) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (p + 1)).setWidth 48) pf 0#8 op 0#8 0#8).run σ := by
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
    ((pc + BitVec.ofNat 64 (p + 1)).setWidth 48) pf 0#8 op 0#8 0#8).run σ <;> rfl

end KrakenRefinement.Model.NopAlign
