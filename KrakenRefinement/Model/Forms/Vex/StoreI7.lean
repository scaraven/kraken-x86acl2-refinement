import KrakenRefinement.Model.Forms.Vex.Zero

/-!
# I-7: the model's VEX store to memory ignores bits 128 and up of the operand

`x86_operand_to_zmm_mem`, the store step of `x86_vmovups_vmovupd_vmovdqu_vex_b` (`VEX 11`/`7F`),
writes memory through `wme_size … (bits_of_int operand 128)` whatever the operand size
(`vendor/x86isa/Out/DecodingAndSpecUtils.lean`). `store_ignores_upper` states the consequence:
with a memory operand (mod ≠ 11) the model's store of a 256-bit value `v` is the same computation
as its store of `v`'s low 128 bits. `i7_counterexample` instantiates it with ymm values 2^200 + 5
and 5: the model stores the same thing for both, while Kraken's `storeAvx` (and the CPU) store
32 different bytes. So `InstrSimFor` is false for `vmovups`/`vmovdqu [m256], ymm`, which stay
out of `S_C` (issue I-7, decision D-Q (i)).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.Vex

theorem bits_of_int_toNat_low128 (v : BitVec 256) :
    bits_of_int ((v.toNat : Nat) : Int) 128 = bits_of_int (((v.setWidth 128).toNat : Nat) : Int) 128
    := by
  rw [bits_of_int_natCast, bits_of_int_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]

variable [SailChoice]

/-- With a memory operand, the model's store of `v` is its store of `v`'s low 128 bits. -/
theorem store_ignores_upper (pm : proc_mode) (rt os : Nat) (ac : Bool) (seg : Nat)
    (addr : BitVec 64) (rex : BitVec 8) (rm : BitVec 3) (md : BitVec 2) (h : md ≠ 3#2)
    (v : BitVec 256) :
    x86_operand_to_zmm_mem pm rt os ac v.toNat seg addr rex rm md =
      x86_operand_to_zmm_mem pm rt os ac (v.setWidth 128).toNat seg addr rex rm md := by
  have h' : (md == 3#2) = false := by simpa using h
  simp only [x86_operand_to_zmm_mem, h', Bool.false_eq_true, ↓reduceIte,
    bits_of_int_toNat_low128]

/-- Two ymm values that differ in bit 200 are stored identically by the model at a memory
operand, at operand size 32. -/
theorem i7_counterexample (pm : proc_mode) (rt : Nat) (ac : Bool) (seg : Nat) (addr : BitVec 64)
    (rex : BitVec 8) (rm : BitVec 3) (md : BitVec 2) (h : md ≠ 3#2) :
    (1#256 <<< 200) + 5#256 ≠ 5#256 ∧
    x86_operand_to_zmm_mem pm rt 32 ac ((1#256 <<< 200) + 5#256).toNat seg addr rex rm md =
      x86_operand_to_zmm_mem pm rt 32 ac (5#256).toNat seg addr rex rm md := by
  refine ⟨by decide, ?_⟩
  rw [store_ignores_upper _ _ _ _ _ _ _ _ _ h, store_ignores_upper _ _ _ _ _ _ _ _ _ h (5#256)]
  rfl

end KrakenRefinement.Model.Vex
