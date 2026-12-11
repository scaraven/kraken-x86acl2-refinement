import KrakenRefinement.Model.Forms.NarrowMem.Mem
import KrakenRefinement.Model.Mem64

/-!
# 16-byte memory accesses in 64-bit user mode (legacy SSE memory operands)

The 16-byte twins of the 1/2/4/8-byte accessor lemmas (`Model/Mem64.lean`,
`Model/Forms/NarrowMem/Mem.lean`), for the legacy SSE moves with a memory operand:

* `memKey_add_inj16`, `getElem?_wrN16_self`: the 16 keys of a write at a canonical address are
  distinct (the `wrN` lemmas of `NarrowMem` stop at 8 bytes);
* `rml128_run`, `rme_size16_run`: the 16-byte read, as `rbAcc 16`;
* `wml128_run`, `wme_size16_run`: the 16-byte write, as `wrN 16` (the model's `app_view` branch).

Both effective-address accessors are stated with `check_alignment? = false`: the legacy SSE
handlers pass `inst_ac? && alignment_checking_enabled_p ()`, and alignment checking is off under
`UserMode64` (rflags.AC = 0, `alignment_checking_enabled_p_run`). So the model performs these
accesses at every address, aligned or not.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Sse

theorem memKey_add_inj16 (x : BitVec 64) {j k : Nat} (hj : j < 16) (hk : k < 16)
    (h : memKey (x + BitVec.ofNat 64 j) = memKey (x + BitVec.ofNat 64 k)) : j = k := by
  rw [memKey_add_ofNat x (by omega), memKey_add_ofNat x (by omega)] at h
  omega

theorem getElem?_wrN16_self (m : Std.ExtHashMap Nat (BitVec 8)) (x : BitVec 64)
    (v : BitVec (8 * 16)) {j : Nat} (hj : j < 16) :
    (wrN 16 m x v)[memKey (x + BitVec.ofNat 64 j)]? = some (wbByte (n := 16) v j) :=
  getElem?_wbMem_self m _ _ 16 (fun _ ha _ hb => memKey_add_inj16 x ha hb) hj

variable [SailChoice]

theorem rml128_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 15, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 16, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (rx : String) :
    (rml128 (x.setWidth 48) rx).run σ = .ok (rbAcc 16 f 16) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h15 := (canonical_iff _).1 (hc 15 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h15
  have hx := (canonical_iff _).1 hc0
  have e15 : (bits_of_int (15 + x.toInt) 49).toInt = 15 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [rml128, run_bind, canonical_address_p_run, ht, e15]
  have h15' : -(2^47 : Int) ≤ 15 + x.toInt ∧ 15 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h15', assert_true_run,
    ↓reduceIte]
  rw [rb_run 16 _ _ f h.app_view hrip]
  · intro k hk; rw [ht]; omega
  · intro k hk; rw [byteKey_setWidth]; exact hmem k hk

theorem address_aligned_p16_run (a : BitVec 48) (mp : Bool) (σ : XState) :
    (address_aligned_p a 16 mp).run σ = .ok ((a &&& bits_of_int 15 48) == 0#48) σ := by
  simp only [address_aligned_p, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    run_bind, show ((16 : Nat) : Int) - 1 = 15 from rfl, check_range_run 0 65 15 (by decide)
      (by decide), run_pure]

/-- The 16-byte effective-address read without an alignment check. -/
theorem rme_size16_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 15, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 16, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) (kw) :
    (rme_size .Mode_64bit 16 x seg rx false kw).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc 16 f 16) 256) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  simp only [rme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 16 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, rml_size, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    address_aligned_p16_run, BitVec.truncate_eq_setWidth, rml128_run h hrip hc f hmem rx]

theorem wml128_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 15, Canonical (x + BitVec.ofNat 64 k)) (v : BitVec 128) :
    (wml128 (x.setWidth 48) v).run σ = .ok () { σ with mem := wrN 16 σ.mem x v } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h15 := (canonical_iff _).1 (hc 15 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h15
  have hx := (canonical_iff _).1 hc0
  have e15 : (bits_of_int (15 + x.toInt) 49).toInt = 15 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [wml128, run_bind, canonical_address_p_run, ht, e15]
  have h15' : -(2^47 : Int) ≤ 15 + x.toInt ∧ 15 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h15', assert_true_run,
    ↓reduceIte]
  rw [run_bind, readReg_run h.app_view]
  simp only [↓reduceIte]
  rw [wb_run 16 _ _ v h.app_view hrip]
  · simp only [wrN, show byteKey (x.setWidth 48) = fun k => memKey (x + BitVec.ofNat 64 k) from
      funext (byteKey_setWidth x)]
  · intro k hk; rw [ht]; omega

/-- The 16-byte effective-address write without an alignment check. -/
theorem wme_size16_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 15, Canonical (x + BitVec.ofNat 64 k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec 128) (kw) :
    (wme_size .Mode_64bit 16 x seg v false kw).run σ =
      .ok () { σ with mem := wrN 16 σ.mem x v } := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ev : bits_of_int (((v.setWidth 256).toNatInt : Nat) : Int) 128 = v := by
    rw [BitVec.toNatInt, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by decide))),
      bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp
  simp only [wme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 16 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, wml_size, Sail.BitVec.truncate, ev, readReg_run h.seg_hidden_attrs,
    address_aligned_p16_run, BitVec.truncate_eq_setWidth]
  exact wml128_run h hrip hc _

end KrakenRefinement.Model.Sse
