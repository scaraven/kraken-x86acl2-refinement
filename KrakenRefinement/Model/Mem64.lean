import KrakenRefinement.Model.Common

/-!
# 8-byte memory and stack accessors in 64-bit user mode

`rme_size`/`rime_size`/`wme_size`/`wime_size` at 8 bytes, reduced to `rbAcc`/`wr64` through the
`rb`/`wb` loop lemmas, and the stack-pointer accessors. Segment registers other than FS/GS only.
-/
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
namespace KrakenRefinement.Model

theorem toInt_add_ofNat_of_canonical {x : BitVec 64} (hx : Canonical x) {k : Nat}
    (hk : k < 2 ^ 47) :
    (x + BitVec.ofNat 64 k).toInt = x.toInt + k := by
  have := (canonical_iff x).1 hx
  rw [BitVec.toInt_add, BitVec.toInt_eq_toNat_bmod (BitVec.ofNat 64 k), BitVec.toNat_ofNat]
  simp only [Int.bmod]; split <;> split <;> omega


theorem toInt_add_ofInt_of_canonical {x : BitVec 64} (hx : Canonical x) {d : Int}
    (hd : -(2 ^ 47 : Int) ≤ d ∧ d < 2 ^ 47) : (x + BitVec.ofInt 64 d).toInt = x.toInt + d := by
  have := (canonical_iff x).1 hx
  have hdi : (BitVec.ofInt 64 d).toInt = d := by
    rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  rw [BitVec.toInt_add, hdi]; apply Int.bmod_eq_of_le <;> omega

theorem truncate_signExtend_49 (y : BitVec 48) :
    Sail.BitVec.truncate (Sail.BitVec.signExtend y 49) 48 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, hi]
  omega
theorem setWidth_signExtend_128 (y : BitVec 48) :
    (Sail.BitVec.signExtend (Sail.BitVec.signExtend y 49) 128).setWidth 64 = y.signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have h128 : i < 128 := by omega
  by_cases h48 : i < 48
  · have h49 : i < 49 := by omega
    simp [hi, h48, h49, h128]
  · by_cases h49 : i < 49 <;> simp [hi, h48, h49, h128, BitVec.msb_signExtend]
theorem truncate_signExtend_32 (y : BitVec 32) :
    Sail.BitVec.truncate (Sail.BitVec.signExtend y 64) 32 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, hi]
  omega
theorem signExtend_48_eq_ofInt (y : BitVec 32) :
    Sail.BitVec.signExtend y 48 = BitVec.ofInt 48 y.toInt := rfl
theorem ofInt_toInt_eq_signExtend (y : BitVec 32) : BitVec.ofInt 64 y.toInt = y.signExtend 64 := rfl
theorem add_ofInt_neg8 (sp : BitVec 64) : sp + BitVec.ofInt 64 (-8) = sp - 8#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl
theorem toInt_bv32_range (y : BitVec 32) : -(2 ^ 47 : Int) ≤ y.toInt ∧ y.toInt < 2 ^ 47 := by
  have := BitVec.toInt_lt (x := y); have := BitVec.le_toInt (x := y)
  constructor <;> omega

variable [SailChoice]

theorem rml64_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 7, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (rx : String) :
    (rml64 (x.setWidth 48) rx).run σ = .ok (rbAcc 8 f 8) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h7 := (canonical_iff _).1 (hc 7 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h7
  have hx := (canonical_iff _).1 hc0
  have e7 : (bits_of_int (7 + x.toInt) 49).toInt = 7 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [rml64, run_bind, canonical_address_p_run, ht, e7]
  have h7' : -(2^47 : Int) ≤ 7 + x.toInt ∧ 7 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h7', assert_true_run,
    ↓reduceIte]
  rw [rb_run 8 _ _ f h.app_view hrip]
  · intro k hk; rw [ht]; omega
  · intro k hk; rw [byteKey_setWidth]; exact hmem k hk

/-- Memory after writing the 8 little-endian bytes of `v` at `x`. -/
def wr64 (m : Std.ExtHashMap Nat (BitVec 8)) (x v : BitVec 64) : Std.ExtHashMap Nat (BitVec 8) :=
  wbMem m (fun k => memKey (x + BitVec.ofNat 64 k)) (wbByte (n := 8) v) 8

theorem wml64_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 7, Canonical (x + BitVec.ofNat 64 k)) (v : BitVec 64) :
    (wml64 (x.setWidth 48) v).run σ = .ok () { σ with mem := wr64 σ.mem x v } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h7 := (canonical_iff _).1 (hc 7 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h7
  have hx := (canonical_iff _).1 hc0
  have e7 : (bits_of_int (7 + x.toInt) 50).toInt = 7 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [wml64, run_bind, canonical_address_p_run, ht, e7]
  have h7' : -(2^47 : Int) ≤ 7 + x.toInt ∧ 7 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h7', assert_true_run,
    ↓reduceIte]
  rw [wb_run 8 _ _ v h.app_view hrip]
  · simp only [wr64, show byteKey (x.setWidth 48) = fun k => memKey (x + BitVec.ofNat 64 k) from
      funext (byteKey_setWidth x)]
  · intro k hk; rw [ht]; omega

theorem ea_to_la_run (x : BitVec 64) (hx : Canonical x) (seg n : Nat)
    (hs : (seg == 4 || seg == 5) = false)
    (σ : XState) : (ea_to_la .Mode_64bit x seg n).run σ = .ok x σ := by
  have := (canonical_iff _).1 hx
  simp only [ea_to_la, in_64bit_mode, hs, run_bind, canonical_address_p_run, decide_eq_true this,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, run_pure]

theorem address_aligned_p8_run (a : BitVec 48) (mp : Bool) (σ : XState) :
    (address_aligned_p a 8 mp).run σ = .ok ((a &&& bits_of_int 7 48) == 0#48) σ := by
  simp only [address_aligned_p, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    run_bind, show ((8 : Nat) : Int) - 1 = 7 from rfl, check_range_run 0 65 7 (by decide)
        (by decide),
    run_pure]

theorem rime_size8_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 7, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) (kw) :
    (rime_size .Mode_64bit 8 x seg rx false kw).run σ = .ok (rbAcc 8 f 8) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  simp only [rime_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 8 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, riml_size, riml64, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    address_aligned_p8_run, BitVec.truncate_eq_setWidth]
  exact rml64_run h hrip hc f hmem rx

theorem rme_size8_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 7, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 8, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) (kw) :
    (rme_size .Mode_64bit 8 x seg rx false kw).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc 8 f 8) 256) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  simp only [rme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 8 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, rml_size, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    address_aligned_p8_run, BitVec.truncate_eq_setWidth, rml64_run h hrip hc f hmem rx]

theorem wime_size8_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 7, Canonical (x + BitVec.ofNat 64 k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec 128) (kw) :
    (wime_size .Mode_64bit 8 x seg v false kw).run σ =
      .ok () { σ with mem := wr64 σ.mem x (v.setWidth 64) } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ev : bits_of_int (v.toNatInt) 64 = v.setWidth 64 := by
    rw [bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNatInt]
  simp only [wime_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 8 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, wiml_size, wiml64, Sail.BitVec.truncate, ev, readReg_run h.seg_hidden_attrs,
    address_aligned_p8_run, BitVec.truncate_eq_setWidth]
  exact wml64_run h hrip hc _

theorem wme_size8_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 7, Canonical (x + BitVec.ofNat 64 k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec 128) (kw) :
    (wme_size .Mode_64bit 8 x seg v false kw).run σ =
      .ok () { σ with mem := wr64 σ.mem x (v.setWidth 64) } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ev : bits_of_int (((v.setWidth 256).toNatInt : Nat) : Int) 64 = v.setWidth 64 := by
    rw [BitVec.toNatInt, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by decide))),
      bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp
  simp only [wme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 8 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, wml_size, Sail.BitVec.truncate, ev, readReg_run h.seg_hidden_attrs,
    address_aligned_p8_run, BitVec.truncate_eq_setWidth]
  exact wml64_run h hrip hc _

omit [SailChoice] in
/-- `wme_size` takes a 256-bit value (I-7 fix); a 128-bit value zero-extended to 256 bits. -/
theorem zeroExtend128_256 (x : BitVec 128) : Sail.BitVec.zeroExtend x 256 = BitVec.setWidth 256 x :=
  rfl

omit [SailChoice] in
/-- A value of at most 128 bits zero-extended to 256 bits, through 128 bits. -/
theorem zeroExtend256 {m : Nat} (v : BitVec m) (hm : m ≤ 128) :
    Sail.BitVec.zeroExtend v 256 = BitVec.setWidth 256 (Sail.BitVec.zeroExtend v 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.zeroExtend, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hm))]

theorem read_sptr_run {σ : XState} {sp : BitVec 64} (hsp : gprGet? σ.regs .rsp = some sp) :
    (read_sptr .Mode_64bit).run σ = .ok sp σ := by
  have := rgfi_run 4#4 σ
  simp only [show regOfIdx 4#4 = .rsp from rfl, hsp] at this
  simp only [read_sptr, run_bind, show (4 : Int) = BitVec.toNatInt 4#4 from rfl, this,
      in_64bit_mode,
    ↓reduceIte, run_pure]

theorem add_to_sptr_run (sp d : BitVec 64) (hc : Canonical (sp + d)) (σ : XState) :
    (add_to_sptr .Mode_64bit sp d).run σ = .ok (sp + d) σ := by
  have e : Sail.BitVec.truncate (bits_of_int (sp.toInt + d.toInt) 65) 64 = sp + d := by
    rw [bits_of_int_eq]; apply BitVec.eq_of_toInt_eq
    simp only [Sail.BitVec.truncate, BitVec.toInt_setWidth, BitVec.toNat_ofInt, BitVec.toInt_add]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    simp only [Int.bmod]
    have h : (sp.toInt + d.toInt) % ((2^65 : Nat) : Int) % ((2^64 : Nat) : Int) =
        (sp.toInt + d.toInt) % ((2^64 : Nat) : Int) := Int.emod_emod_of_dvd _ (by decide)
    simp only [Int.natCast_pow] at h ⊢
    rw [h]
  have := (canonical_iff _).1 hc
  simp only [add_to_sptr, in_64bit_mode, ↓reduceIte, run_bind, e, canonical_address_p_run,
    decide_eq_true this, run_pure]

theorem write_sptr_run {σ : XState} (hlog : σ.regs.get? .log_register_writes = some false)
    (v : BitVec 64) :
    (write_sptr .Mode_64bit v).run σ = .ok () { σ with regs := gprSet σ.regs .rsp v } := by
  simp only [write_sptr, in_64bit_mode, ↓reduceIte, show (4 : Int) = BitVec.toNatInt 4#4 from rfl]
  exact write_rgfi_run 4#4 v hlog

theorem add_to_iptr_int_run (σ : XState) {x : BitVec 64} (d : Int) (hx : Canonical x)
    (hd : -(2 ^ 47 : Int) ≤ d ∧ d < 2 ^ 47) (hxd : Canonical (x + BitVec.ofInt 64 d)) :
    (add_to_iptr .Mode_64bit (x.setWidth 48) (BitVec.ofInt 48 d)).run σ =
      .ok ((x + BitVec.ofInt 64 d).setWidth 48) σ := by
  have hdi : (BitVec.ofInt 48 d).toInt = d := by
    rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  have hsum := toInt_add_ofInt_of_canonical hx hd
  have hc := hxd; rw [canonical_iff, hsum] at hc
  simp only [add_to_iptr, run_bind, in_64bit_mode, ↓reduceIte, canonical_address_p_run,
    toInt_setWidth48_of_canonical hx, hdi, bits_of_int_eq]
  generalize hv : x.toInt + d = v at hc hsum
  have h49 : (BitVec.ofInt 49 v).toInt = v := by
    rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; split <;> omega
  simp only [h49, decide_eq_true hc, ↓reduceIte, run_pure]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [toInt_setWidth48_of_canonical hxd, hsum, Sail.BitVec.truncate, BitVec.truncate_eq_setWidth,
    BitVec.toInt_setWidth, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  simp only [Int.bmod]; split <;> omega

theorem rml32_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 4, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (rx : String) :
    (rml32 (x.setWidth 48) rx).run σ = .ok (rbAcc 4 f 4) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h3 := (canonical_iff _).1 (hc 3 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h3
  have hx := (canonical_iff _).1 hc0
  have e3 : (bits_of_int (3 + x.toInt) 49).toInt = 3 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [rml32, run_bind, canonical_address_p_run, ht, e3]
  have h3' : -(2^47 : Int) ≤ 3 + x.toInt ∧ 3 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h3', assert_true_run,
    ↓reduceIte]
  rw [rb_run 4 _ _ f h.app_view hrip]
  · intro k hk; rw [ht]; omega
  · intro k hk; rw [byteKey_setWidth]; exact hmem k hk

theorem address_aligned_p4_run (a : BitVec 48) (σ : XState) :
    (address_aligned_p a 4 false).run σ = .ok ((a &&& bits_of_int 3 48) == 0#48) σ := by
  simp only [address_aligned_p, Nat.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    run_bind, show ((4 : Nat) : Int) - 1 = 3 from rfl, check_range_run 0 65 3 (by decide)
        (by decide),
    run_pure]

theorem rime_size4_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 4, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) :
    (rime_size .Mode_64bit 4 x seg rx false { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.signExtend (rbAcc 4 f 4) 64) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  simp only [rime_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 4 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, riml_size, riml32, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    address_aligned_p4_run, BitVec.truncate_eq_setWidth, rml32_run h hrip hc f hmem rx]
end KrakenRefinement.Model
