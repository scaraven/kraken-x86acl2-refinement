import KrakenRefinement.Model.Forms.Vex.Zero

/-!
# I-7: the model's VEX store to memory ignores bits 128 and up of the operand

`x86_operand_to_zmm_mem`, the store step of `x86_vmovups_vmovupd_vmovdqu_vex_b` (`VEX 11`/`7F`),
writes memory through `wme_size … (bits_of_int operand 128)` whatever the operand size
(`vendor/x86isa/Out/DecodingAndSpecUtils.lean`). What is proved here, and what is not:

* `store_ignores_upper` (proved): with a memory operand (mod ≠ 11), the store step on a 256-bit
  value `v` is the same computation as on `v`'s low 128 bits, at every operand size. It is the
  cause of I-7, not the defect itself: at operand size 16 (the xmm store) it is harmless.
* `i7_store_step` (proved): the instance at operand size 32 with the ymm values 2^200 + 5 and 5.
* `i7_kraken_bytes` (proved): the 32 bytes Kraken's `MachineData.storeAvx` hands to
  `Mem.storeInt` (`Int.toBytes 32 v.toInt`) differ for the same two values, at byte 25.
* Not proved: that `x86_vmovups_vmovupd_vmovdqu_vex_b` with VEX.L = 1 reaches this step with the
  full ymm value at operand size 32, and that `wme_size … 32` then writes 16 zero bytes. Hence
  "`InstrSimFor` is false for `vmovups`/`vmovdqu [m256], ymm`" is by reading of those two
  functions, not a Lean theorem. The forms stay out of `S_C` (issue I-7, decision D-Q (i);
  `Ext.not_extX_ymm_store`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.Vex

theorem bits_of_int_toNat_low128 (v : BitVec 256) :
    bits_of_int ((v.toNat : Nat) : Int) 128 =
      bits_of_int (((v.setWidth 128).toNat : Nat) : Int) 128 := by
  rw [bits_of_int_natCast, bits_of_int_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]

/-- Kraken's 32-byte store (`storeAvx` → `Mem.storeInt … 32 v.toInt`) of the same two values
writes different bytes: byte 25 is 1 for 2^200 + 5 and 0 for 5. -/
theorem i7_kraken_bytes :
    (Int.toBytes 32 ((1#256 <<< 200) + 5#256).toInt)[25]? = some 1 ∧
      (Int.toBytes 32 (5#256).toInt)[25]? = some 0 := by
  decide +kernel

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

/-- The store step at operand size 32 is the same for the ymm values 2^200 + 5 and 5. -/
theorem i7_store_step (pm : proc_mode) (rt : Nat) (ac : Bool) (seg : Nat) (addr : BitVec 64)
    (rex : BitVec 8) (rm : BitVec 3) (md : BitVec 2) (h : md ≠ 3#2) :
    (1#256 <<< 200) + 5#256 ≠ 5#256 ∧
    x86_operand_to_zmm_mem pm rt 32 ac ((1#256 <<< 200) + 5#256).toNat seg addr rex rm md =
      x86_operand_to_zmm_mem pm rt 32 ac (5#256).toNat seg addr rex rm md := by
  refine ⟨by decide, ?_⟩
  rw [store_ignores_upper _ _ _ _ _ _ _ _ _ h, store_ignores_upper _ _ _ _ _ _ _ _ _ h (5#256)]
  rfl

end KrakenRefinement.Model.Vex
