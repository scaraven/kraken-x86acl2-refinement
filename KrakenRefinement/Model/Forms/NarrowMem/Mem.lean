import KrakenRefinement.Model.Lib.MovStore32
import KrakenRefinement.Model.Lib.AluImm

/-!
# B4 `NarrowMem`, model side: 1- and 2-byte memory accesses, 16-bit register reads

* `wrN n`: the memory after writing the `n` little-endian bytes of a value (`wr32` for any `n`);
  `getElem?_wrN_self`, `getElem?_wrN_of_ne` for `n ≤ 8`;
* `wml08_run`, `wme_size1_run`, `wml16_run`, `wme_size2_run`: the 1- and 2-byte writes;
* `rml16_run`, `rme_size2_run`: the 2-byte read (`rme_size1_run` is in the library);
* `rgfi_size2_run`: the operand-size-2 register read (`rr16`), zero-extended to 64 bits.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.NarrowMem

/-- Memory after writing the `n` little-endian bytes of `v` at `x`. -/
def wrN (n : Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (x : BitVec 64) (v : BitVec (8 * n)) :
    Std.ExtHashMap Nat (BitVec 8) :=
  wbMem m (fun k => memKey (x + BitVec.ofNat 64 k)) (wbByte (n := n) v) n

theorem getElem?_wrN_self {n : Nat} (hn : n ≤ 8) (m : Std.ExtHashMap Nat (BitVec 8))
    (x : BitVec 64) (v : BitVec (8 * n)) {j : Nat} (hj : j < n) :
    (wrN n m x v)[memKey (x + BitVec.ofNat 64 j)]? = some (wbByte (n := n) v j) :=
  getElem?_wbMem_self m _ _ n (fun _ ha _ hb => memKey_add_inj x (by omega) (by omega)) hj

theorem getElem?_wrN_of_ne (n : Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (x : BitVec 64)
    (v : BitVec (8 * n)) {q : Nat} (hq : ∀ k < n, memKey (x + BitVec.ofNat 64 k) ≠ q) :
    (wrN n m x v)[q]? = m[q]? :=
  getElem?_wbMem_of_ne m _ _ n q hq

variable [SailChoice]

theorem wml08_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : Canonical x) (v : BitVec 8) :
    (wml08 (x.setWidth 48) v).run σ = .ok () { σ with mem := wrN 1 σ.mem x v } := by
  have ht := toInt_setWidth48_of_canonical hc
  have hx := (canonical_iff _).1 hc
  rw [wml08, wb_run 1 _ _ v h.app_view hrip]
  · simp only [wrN, show byteKey (x.setWidth 48) = fun k => memKey (x + BitVec.ofNat 64 k) from
      funext (byteKey_setWidth x)]
  · intro k hk; rw [ht]; omega

theorem wme_size1_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hc : Canonical x) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec 128) (ac : Bool) (kw) :
    (wme_size .Mode_64bit 1 x seg v ac kw).run σ =
      .ok () { σ with mem := wrN 1 σ.mem x (v.setWidth 8) } := by
  have ev : bits_of_int (((v.setWidth 256).toNatInt : Nat) : Int) 8 = v.setWidth 8 := by
    rw [BitVec.toNatInt, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by decide))),
      bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp
  simp only [wme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc seg 1 hs, wml_size, Sail.BitVec.truncate,
    ev, readReg_run h.seg_hidden_attrs, address_aligned_p, Bool.or_true, Bool.not_true,
    BitVec.truncate_eq_setWidth]
  exact wml08_run h hrip hc _

theorem wml16_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 1, Canonical (x + BitVec.ofNat 64 k)) (v : BitVec 16) :
    (wml16 (x.setWidth 48) v).run σ = .ok () { σ with mem := wrN 2 σ.mem x v } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h1 := (canonical_iff _).1 (hc 1 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h1
  have hx := (canonical_iff _).1 hc0
  have e1 : (bits_of_int (1 + x.toInt) 49).toInt = 1 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [wml16, run_bind, canonical_address_p_run, ht, e1]
  have h1' : -(2^47 : Int) ≤ 1 + x.toInt ∧ 1 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h1', assert_true_run,
    ↓reduceIte]
  rw [wb_run 2 _ _ v h.app_view hrip]
  · simp only [wrN, show byteKey (x.setWidth 48) = fun k => memKey (x + BitVec.ofNat 64 k) from
      funext (byteKey_setWidth x)]
  · intro k hk; rw [ht]; omega

theorem address_aligned_p2_run (a : BitVec 48) (mp : Bool) (σ : XState) :
    (address_aligned_p a 2 mp).run σ = .ok ((a &&& bits_of_int 1 48) == 0#48) σ := by
  simp only [address_aligned_p, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    run_bind, show ((2 : Nat) : Int) - 1 = 1 from rfl, check_range_run 0 65 1 (by decide)
    (by decide), run_pure]

theorem wme_size2_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 1, Canonical (x + BitVec.ofNat 64 k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec 128) (kw) :
    (wme_size .Mode_64bit 2 x seg v false kw).run σ =
      .ok () { σ with mem := wrN 2 σ.mem x (v.setWidth 16) } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ev : bits_of_int (((v.setWidth 256).toNatInt : Nat) : Int) 16 = v.setWidth 16 := by
    rw [BitVec.toNatInt, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by decide))),
      bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp
  simp only [wme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 2 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, wml_size, Sail.BitVec.truncate, ev, readReg_run h.seg_hidden_attrs,
    BitVec.truncate_eq_setWidth, address_aligned_p2_run]
  exact wml16_run h hrip hc _

theorem rml16_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 1, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 2, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (rx : String) :
    (rml16 (x.setWidth 48) rx).run σ = .ok (rbAcc 2 f 2) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h1 := (canonical_iff _).1 (hc 1 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h1
  have hx := (canonical_iff _).1 hc0
  have e1 : (bits_of_int (1 + x.toInt) 49).toInt = 1 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [rml16, run_bind, canonical_address_p_run, ht, e1]
  have h1' : -(2^47 : Int) ≤ 1 + x.toInt ∧ 1 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true h1', ↓reduceIte]
  rw [rb_run 2 _ _ f h.app_view hrip]
  · intro k hk; rw [ht]; omega
  · intro k hk; rw [byteKey_setWidth]; exact hmem k hk

theorem rme_size2_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r)
    {x : BitVec 64} (hc : ∀ k ≤ 1, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 2, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) (kw) :
    (rme_size .Mode_64bit 2 x seg rx false kw).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc 2 f 2) 256) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  simp only [rme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 2 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, rml_size, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    BitVec.truncate_eq_setWidth, address_aligned_p2_run, rml16_run h hrip hc f hmem rx]

theorem rgfi_size2_run (i : BitVec 4) (rex : BitVec 8) (σ : XState) :
    (rgfi_size (bits_of_int 2 4) i rex).run σ =
      match gprGet? σ.regs (regOfIdx i) with
      | some v => .ok ((v.setWidth 16).setWidth 64) σ
      | none => .error .Unreachable σ := by
  simp +decide only [rgfi_size, rr16, ↓reduceIte, run_bind, rgfi_run]
  cases gprGet? σ.regs (regOfIdx i) <;> simp [Sail.BitVec.zeroExtend, Sail.BitVec.truncate]

end KrakenRefinement.Model.NarrowMem
