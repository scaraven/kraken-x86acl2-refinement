import KrakenRefinement.Model.Arith
import KrakenRefinement.Model.Mode

/-!
# Instruction fetch and prefix decoding (DESIGN §6.3, strategy point 3)

`rme08` at the sign-extended 48-bit rip reads the byte at `memKey`. `get_prefixes` on the byte
patterns of the pilot: no legacy prefix, an optional REX byte (0x40..0x4F, fields symbolic), then
the opcode.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

omit [SailChoice] in
theorem rbAcc_one (f : Nat → BitVec 8) : rbAcc 1 f 1 = f 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [rbAcc, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

omit [SailChoice] in
theorem toInt_bv48_range (a : BitVec 48) : -(2 ^ 47 : Int) ≤ a.toInt ∧ a.toInt < 2 ^ 47 :=
  ⟨BitVec.le_toInt a, BitVec.toInt_lt⟩

/-- `rb` of one byte at the 48-bit truncation of `x`. -/
theorem rb1_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (x : BitVec 64) {b : BitVec 8}
    (hb : σ.mem[memKey x]? = some b) : (rb 1 (x.setWidth 48) ":X").run σ = .ok b σ := by
  have hrb := rb_run (σ := σ) 1 (x.setWidth 48) ":X" (fun _ => b) h.app_view hrip
    (fun k hk => by have := toInt_bv48_range (x.setWidth 48); omega)
    (fun k hk => by
      obtain rfl : k = 0 := (by omega)
      rw [byteKey_setWidth]; exact (BitVec.add_zero x).symm ▸ hb)
  rwa [rbAcc_one] at hrb

/-- Fetch one code byte at the 48-bit truncation of `x`. -/
theorem rme08_fetch_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (x : BitVec 64) {b : BitVec 8}
    (hb : σ.mem[memKey x]? = some b) :
    (rme08 .Mode_64bit (Sail.BitVec.signExtend (x.setWidth 48) 64) 1 ":X").run σ = .ok b σ := by
  have hrb := rb1_run h hrip x hb
  simp only [rme08, ea_to_la, rml08, run_bind, run_pure, in_64bit_mode,
      readReg_run h.seg_hidden_attrs]
  have hse : (Sail.BitVec.signExtend (x.setWidth 48) 64).toInt = (x.setWidth 48).toInt :=
    BitVec.toInt_signExtend_of_le (by omega)
  have htr : Sail.BitVec.truncate
      (Sail.BitVec.signExtend (x.setWidth 48) 64) 48 = x.setWidth 48 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Sail.BitVec.truncate, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, hi]
    omega
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, run_pure, Nat.reduceBEq,
    Bool.or_false, run_bind,
    canonical_address_p_run, hse, decide_eq_true (toInt_bv48_range _), Bool.not_true, htr, hrb]

theorem check_range_run (lo hi i : Int) (h1 : lo ≤ i) (h2 : i ≤ hi) (σ : XState) :
    (check_range lo hi i).run σ = .ok i σ := by
  simp [check_range, h1, h2]; rfl

omit [SailChoice] in
/-- A REX byte (0x40..0x4F) has prefix-table code 0 and passes the model's REX test. -/
theorem rex_byte_facts (b : BitVec 8) (h1 : 0x40 ≤ b.toNat) (h2 : b.toNat ≤ 0x4F) :
    get_one_byte_prefix_array_code b = 0 ∧
      (bits_of_int (ash_int (BitVec.toNatInt b) (-4)) 4 == 4#4) = true := by
  have : b = 0x40#8 ∨ b = 0x41#8 ∨ b = 0x42#8 ∨ b = 0x43#8 ∨ b = 0x44#8 ∨ b = 0x45#8 ∨
      b = 0x46#8 ∨ b = 0x47#8 ∨ b = 0x48#8 ∨ b = 0x49#8 ∨ b = 0x4A#8 ∨ b = 0x4B#8 ∨ b = 0x4C#8 ∨
      b = 0x4D#8 ∨ b = 0x4E#8 ∨ b = 0x4F#8 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- One REX byte at `x`: record it and continue at `x + 1`. -/
theorem get_prefixes_rex_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : Canonical x)
    (hx1 : Canonical (x + 1#64)) {b : BitVec 8} (hb : σ.mem[memKey x]? = some b)
    (hb1 : 0x40 ≤ b.toNat) (hb2 : b.toNat ≤ 0x4F) (fuel : Int) (hf : 0 < fuel) (cnt : Nat)
    (hc1 : 0 < cnt) (hc2 : cnt ≤ 15) (pf : BitVec 52) (rex : BitVec 8) :
    (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
      (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48) pf b (cnt - 1)).run σ := by
  obtain ⟨hcode, hrex⟩ := rex_byte_facts b hb1 hb2
  have hf' : (fuel ≤b 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have hc' : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  rw [get_prefixes_fuel.eq_1]
  simp only [hf', hc', Bool.false_eq_true, ↓reduceIte, run_bind, rme08_fetch_run h hrip x hb,
      hcode, in_64bit_mode, Bool.true_and, hrex,
    ↓reduceIte, add_to_iptr_run σ 1 hx (by decide) hx1,
    check_range_run 0 15 ((cnt : Int) - 1) (by omega) (by omega)]
  rw [show ((cnt : Int) - 1).toNat = cnt - 1 by omega]
  cases (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48) pf b (cnt - 1)).run σ <;>
    rfl

/-- A non-prefix, non-REX byte at `x` ends the prefix scan: it becomes `nxt`, and `num` counts the
bytes scanned before it. -/
theorem get_prefixes_opcode_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} {b : BitVec 8}
    (hb : σ.mem[memKey x]? = some b) (hcode : get_one_byte_prefix_array_code b = 0)
    (hnrex : (bits_of_int (ash_int (BitVec.toNatInt b) (-4)) 4 == 4#4) = false)
    (fuel : Int) (hf : 0 < fuel) (cnt : Nat) (hc1 : 0 < cnt) (pf : BitVec 52) (rex : BitVec 8) :
    (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
      .ok (_update_prefixes_num (_update_prefixes_nxt pf b) (bits_of_int (15 - (cnt : Int)) 4),
          rex) σ := by
  have hf' : (fuel ≤b 0) = false := by simp only [decide_eq_false_iff_not]; omega
  have hc' : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  rw [get_prefixes_fuel.eq_1]
  simp only [hf', hc', Bool.false_eq_true, ↓reduceIte, run_bind, rme08_fetch_run h hrip x hb, hcode,
    in_64bit_mode, Bool.true_and, hnrex]
  rfl

end KrakenRefinement.Model
