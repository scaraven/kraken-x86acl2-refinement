import KrakenRefinement.Model.Forms.Vex.Zero

/-!
# I-7: the model's VEX store to memory, before and after the translator fix

Until round 4 stage P4, `x86_operand_to_zmm_mem`, the store step of
`x86_vmovups_vmovupd_vmovdqu_vex_b` and `x86_vmovaps_vmovapd_vmovdqa_vex_b` (`VEX 11`/`7F`/`29`),
wrote memory through `wme_size … (bits_of_int operand 128)`: the translator had forced `wme_size`'s
value to 128 bits, so a VEX.256 store wrote the low 16 bytes of the ymm register and 16 zero bytes
(issue I-7). Stage P4 fixed the translator (`vendor/translator`, REGEN-2026-NOTES item 21);
the step is now `wme_size … (bits_of_int operand 256)`.

* `store_value_full` (proved): the value the step now passes for a 256-bit operand `v` is `v`.
  The two statements of stage E12 that stated the defect (`store_ignores_upper`,
  `i7_store_step`) are false for the fixed model and were removed; the store step at operand size
  32 is `Model/Forms/Vex/StoreY.lean` (`vmov_b_mem_run_y`).
* `i7_kraken_bytes` (proved): the 32 bytes Kraken's `MachineData.storeAvx` hands to
  `Mem.storeInt` (`Int.toBytes 32 v.toInt`) differ for the ymm values 2^200 + 5 and 5, at byte 25,
  so a store that dropped the upper half (the round-3 model) could not simulate Kraken.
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

/-- The value the fixed model's store step passes for a 256-bit operand `v` is `v` itself. -/
theorem store_value_full (v : BitVec 256) : bits_of_int ((v.toNat : Nat) : Int) 256 = v := by
  rw [bits_of_int_natCast]
  simp [Sail.BitVec.zeroExtend]

end KrakenRefinement.Model.Vex
