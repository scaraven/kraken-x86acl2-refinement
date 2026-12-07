import KrakenRefinement.Model.Mem64

/-!
# Effective addresses `[base + disp8]` and `[base + disp32]` (ModRM mod = 01/10, no SIB)
-/
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
namespace KrakenRefinement.Model
theorem bits_of_int_toInt_add (a b : BitVec 64) : bits_of_int (a.toInt + b.toInt) 64 = a + b := by
  rw [bits_of_int_eq]; apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_add]

variable [SailChoice]

theorem rime_size1_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hx : Canonical x) {b : BitVec 8} (hb : σ.mem[memKey x]? = some b) :
    (rime_size .Mode_64bit 1 x 1 ":X" false { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.signExtend b 64) σ := by
  have hrb := rb_run (σ := σ) 1 (x.setWidth 48) ":X" (fun _ => b) h.app_view hrip
    (fun k hk => by have := toInt_bv48_range (x.setWidth 48); omega)
    (fun k hk => by
      obtain rfl : k = 0 := (by omega)
      rw [byteKey_setWidth]; exact (BitVec.add_zero x).symm ▸ hb)
  rw [rbAcc_one] at hrb
  simp only [rime_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hx 1 1 (by decide), Bool.not_false, Bool.true_or,
    Bool.not_true, riml_size, riml08, rml08, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    address_aligned_p, BitVec.truncate_eq_setWidth, hrb]

theorem effaddr_disp8_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : Canonical x) {d : BitVec 8}
    (hd : σ.mem[memKey x]? = some d) (rex : BitVec 8) (rm : BitVec 3) (hrm : rm ≠ 4#3) (sib : BitVec 8)
    {base : BitVec 64} (hbase : gprGet? σ.regs (regOfIdx (reg_index rm rex 0#2)) = some base) :
    (x86_effective_addr .Mode_64bit false (x.setWidth 48) rex rm 1#2 sib 0#3).run σ =
      .ok (base + d.signExtend 64, 1) σ := by
  have hrm' : (eq_bits_nat rm 4) = false := by
    have : rm.toNat ≠ 4 := fun e => hrm (BitVec.eq_of_toNat_eq e)
    simp [eq_bits_nat, BitVec.toNatInt]; omega
  have hx' : Sail.BitVec.signExtend (x.setWidth 48) 64 = x := hx
  have hrg := rgfi_run (reg_index rm rex 0#2) σ
  rw [hbase] at hrg
  have hr1 := rime_size1_run h hrip hx hd
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, hrm', hx']
  simp +decide only [show eq_bits_nat (1#2) 0 = false by decide, show eq_bits_nat (1#2) 1 = true by decide,
    Bool.false_eq_true, ↓reduceIte, run_pure, run_bind, hr1, hrg]
  simp only [Sail.BitVec.signExtend, bits_of_int_toInt_add]

theorem effaddr_disp32_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8) (hd : ∀ k < 4, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k))
    (rex : BitVec 8) (rm : BitVec 3) (hrm : rm ≠ 4#3) (sib : BitVec 8)
    {base : BitVec 64} (hbase : gprGet? σ.regs (regOfIdx (reg_index rm rex 0#2)) = some base) :
    (x86_effective_addr .Mode_64bit false (x.setWidth 48) rex rm 2#2 sib 0#3).run σ =
      .ok (base + (rbAcc 4 f 4).signExtend 64, 4) σ := by
  have hrm' : (eq_bits_nat rm 4) = false := by
    have : rm.toNat ≠ 4 := fun e => hrm (BitVec.eq_of_toNat_eq e)
    simp [eq_bits_nat, BitVec.toNatInt]; omega
  have hx0 : Canonical x := by simpa using hx 0 (by omega)
  have hx' : Sail.BitVec.signExtend (x.setWidth 48) 64 = x := hx0
  have hrg := rgfi_run (reg_index rm rex 0#2) σ
  rw [hbase] at hrg
  have hr4 := rime_size4_run h hrip hx f hd 1 (by decide) ":X"
  simp only [x86_effective_addr, run_bind, select_address_size, in_64bit_mode, ↓reduceIte, run_pure,
    Int.reduceBEq, Bool.false_eq_true, x86_effective_addr_32_64, hrm', hx']
  simp +decide only [show eq_bits_nat (2#2) 0 = false by decide, show eq_bits_nat (2#2) 1 = false by decide,
    show eq_bits_nat (2#2) 2 = true by decide, Bool.false_eq_true, ↓reduceIte, run_pure, run_bind, hr4, hrg]
  simp only [Sail.BitVec.signExtend, bits_of_int_toInt_add]
end KrakenRefinement.Model
