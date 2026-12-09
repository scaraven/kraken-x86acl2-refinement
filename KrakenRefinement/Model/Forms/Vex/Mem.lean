import KrakenRefinement.Model.Forms.Sse.Mem

/-!
# 32-byte memory reads in 64-bit user mode (VEX.256 loads)

The 32-byte twin of `rml128_run`/`rme_size16_run` (`Model/Forms/Sse/Mem.lean`), for the
VEX.256 loads `vmovups`/`vmovdqu ymm, [m]`:

* `rml256_run`: the 32-byte read (the model's `app_view` branch), as `rbAcc 32`;
* `rme_size32_run`: the 32-byte effective-address read without an alignment check.

There is no 32-byte write lemma: the only VEX.256 stores of Kraken's operations are the ymm stores
excluded by I-7 (`Model/Forms/Vex/StoreI7.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Vex

variable [SailChoice]

theorem rml256_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 31, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 32, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (rx : String) :
    (rml256 (x.setWidth 48) rx).run σ = .ok (rbAcc 32 f 32) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  have ht := toInt_setWidth48_of_canonical hc0
  have h31 := (canonical_iff _).1 (hc 31 (by omega))
  rw [toInt_add_ofNat_of_canonical hc0 (by decide)] at h31
  have hx := (canonical_iff _).1 hc0
  have e31 : (bits_of_int (31 + x.toInt) 49).toInt = 31 + x.toInt := by
    rw [bits_of_int_eq, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp only [rml256, run_bind, canonical_address_p_run, ht, e31]
  have h31' : -(2^47 : Int) ≤ 31 + x.toInt ∧ 31 + x.toInt < 2^47 := by omega
  simp only [decide_eq_true (And.intro hx.1 hx.2), decide_eq_true h31', assert_true_run,
    ↓reduceIte]
  rw [run_bind, readReg_run h.app_view]
  simp only [↓reduceIte]
  rw [rb_run 32 _ _ f h.app_view hrip]
  · intro k hk; rw [ht]; omega
  · intro k hk; rw [byteKey_setWidth]; exact hmem k hk

theorem address_aligned_p32_run (a : BitVec 48) (mp : Bool) (σ : XState) :
    (address_aligned_p a 32 mp).run σ = .ok ((a &&& bits_of_int 31 48) == 0#48) σ := by
  simp only [address_aligned_p, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    run_bind, show ((32 : Nat) : Int) - 1 = 31 from rfl, check_range_run 0 65 31 (by decide)
      (by decide), run_pure]

/-- The 32-byte effective-address read without an alignment check. -/
theorem rme_size32_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hc : ∀ k ≤ 31, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 32, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) (kw) :
    (rme_size .Mode_64bit 32 x seg rx false kw).run σ = .ok (rbAcc 32 f 32) σ := by
  have hc0 : Canonical x := canonical_of_offsets hc
  simp only [rme_size, in_64bit_mode, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_bind, run_pure, ea_to_la_run x hc0 seg 32 hs, Bool.not_false, Bool.true_or,
    Bool.not_true, rml_size, Sail.BitVec.truncate, readReg_run h.seg_hidden_attrs,
    address_aligned_p32_run, BitVec.truncate_eq_setWidth, rml256_run h hrip hc f hmem rx]

end KrakenRefinement.Model.Vex
