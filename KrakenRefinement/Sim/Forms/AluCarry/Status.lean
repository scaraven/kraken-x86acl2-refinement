import KrakenRefinement.Model.Forms.AluCarry.Dispatch
import KrakenRefinement.Sim.Lib.AluRR32

/-!
# Batch `AluCarry`, Kraken side: the carry-in and the status of `adc`/`sbb`

Kraken's `adc dst, src` computes `v := src + dst + cf` and `sbb dst, src` computes
`v := dst - src - cf`, with `cf` its status carry (`Sem` `.adc`/`.sbb`). `R` relates that carry
to rflags bit 0 (`FlagsAgree`), so `cfIn f = cf.toNat` (`cfIn_eq`). The status lemmas restate
Kraken's `from_result` in the Boolean shape of `adcFlags`/`sbbFlags` (Model/Forms/AluCarry/Spec).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluCarry

namespace KrakenRefinement.Sim.AluCarry

/-- The model's carry-in is Kraken's carry flag. -/
theorem cfIn_eq {f : BitVec 32} {c : Bool} (h : f[0] = c) : cfIn f = c.toNat := by
  subst h
  simp only [cfIn, _get_rflagsbits_cf, Sail.BitVec.extractLsb, BitVec.extractLsb_toNat,
    Nat.shiftRight_zero]
  rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
  cases h : f.toNat % 2 == 1 <;> simp_all <;> omega

/-- Kraken's `adc` result `src + dst + c` is `adcRes dst src c`. -/
theorem adc_res_comm {w : Nat} (x y : BitVec w) (c : Nat) :
    y + x + BitVec.ofNat w c = adcRes x y c := by
  rw [adcRes, BitVec.add_comm y x]

theorem adc_status64 (x y : BitVec 64) (c : Bool) :
    StatusFlags.from_result (y + x + BitVec.ofNat 64 c.toNat) {
      cf := (y + x + BitVec.ofNat 64 c.toNat).unsigned != y.unsigned + x.unsigned + (c.toNat : Int)
      af := ((y + x + BitVec.ofNat 64 c.toNat).take 4).unsigned !=
        (y.take 4).unsigned + (x.take 4).unsigned + (c.toNat : Int),
      of := (y + x + BitVec.ofNat 64 c.toNat).signed != y.signed + x.signed + (c.toNat : Int) } =
    ⟨(adcRes x y c.toNat).toNat != x.toNat + y.toNat + c.toNat,
      bitCount ((adcRes x y c.toNat).toNat % 256) % 2 == 0,
      (adcRes x y c.toNat).toNat % 16 != x.toNat % 16 + y.toNat % 16 + c.toNat,
      adcRes x y c.toNat == 0, (adcRes x y c.toNat).msb,
      (adcRes x y c.toNat).toInt != x.toInt + y.toInt + (c.toNat : Int)⟩ := by
  rw [adc_res_comm, status_from_result]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, StatusFlags.mk.injEq, true_and]
  have := Bool.toNat_le c
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Int.add_comm y.toInt]

theorem adc_status32 (x y : BitVec 32) (c : Bool) :
    StatusFlags.from_result (y + x + BitVec.ofNat 32 c.toNat) {
      cf := (y + x + BitVec.ofNat 32 c.toNat).unsigned != y.unsigned + x.unsigned + (c.toNat : Int)
      af := ((y + x + BitVec.ofNat 32 c.toNat).take 4).unsigned !=
        (y.take 4).unsigned + (x.take 4).unsigned + (c.toNat : Int),
      of := (y + x + BitVec.ofNat 32 c.toNat).signed != y.signed + x.signed + (c.toNat : Int) } =
    ⟨(adcRes x y c.toNat).toNat != x.toNat + y.toNat + c.toNat,
      bitCount ((adcRes x y c.toNat).toNat % 256) % 2 == 0,
      (adcRes x y c.toNat).toNat % 16 != x.toNat % 16 + y.toNat % 16 + c.toNat,
      adcRes x y c.toNat == 0, (adcRes x y c.toNat).msb,
      (adcRes x y c.toNat).toInt != x.toInt + y.toInt + (c.toNat : Int)⟩ := by
  rw [adc_res_comm, status_from_result32]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, StatusFlags.mk.injEq, true_and]
  have := Bool.toNat_le c
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Int.add_comm y.toInt]

theorem sbb_status64 (x y : BitVec 64) (c : Bool) :
    StatusFlags.from_result (x - y - BitVec.ofNat 64 c.toNat) {
      cf := (x - y - BitVec.ofNat 64 c.toNat).unsigned != x.unsigned - y.unsigned - (c.toNat : Int)
      af := ((x - y - BitVec.ofNat 64 c.toNat).take 4).unsigned !=
        (x.take 4).unsigned - (y.take 4).unsigned - (c.toNat : Int),
      of := (x - y - BitVec.ofNat 64 c.toNat).signed != x.signed - y.signed - (c.toNat : Int) } =
    ⟨((sbbRes x y c.toNat).toNat : Int) != (x.toNat : Int) - y.toNat - c.toNat,
      bitCount ((sbbRes x y c.toNat).toNat % 256) % 2 == 0,
      (((sbbRes x y c.toNat).toNat % 16 : Nat) : Int) !=
        ((x.toNat % 16 : Nat) : Int) - ((y.toNat % 16 : Nat) : Int) - c.toNat,
      sbbRes x y c.toNat == 0, (sbbRes x y c.toNat).msb,
      (sbbRes x y c.toNat).toInt != x.toInt - y.toInt - (c.toNat : Int)⟩ := by
  rw [status_from_result]
  simp only [sbbRes, BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]

theorem sbb_status32 (x y : BitVec 32) (c : Bool) :
    StatusFlags.from_result (x - y - BitVec.ofNat 32 c.toNat) {
      cf := (x - y - BitVec.ofNat 32 c.toNat).unsigned != x.unsigned - y.unsigned - (c.toNat : Int)
      af := ((x - y - BitVec.ofNat 32 c.toNat).take 4).unsigned !=
        (x.take 4).unsigned - (y.take 4).unsigned - (c.toNat : Int),
      of := (x - y - BitVec.ofNat 32 c.toNat).signed != x.signed - y.signed - (c.toNat : Int) } =
    ⟨((sbbRes x y c.toNat).toNat : Int) != (x.toNat : Int) - y.toNat - c.toNat,
      bitCount ((sbbRes x y c.toNat).toNat % 256) % 2 == 0,
      (((sbbRes x y c.toNat).toNat % 16 : Nat) : Int) !=
        ((x.toNat % 16 : Nat) : Int) - ((y.toNat % 16 : Nat) : Int) - c.toNat,
      sbbRes x y c.toNat == 0, (sbbRes x y c.toNat).msb,
      (sbbRes x y c.toNat).toInt != x.toInt - y.toInt - (c.toNat : Int)⟩ := by
  rw [status_from_result32]
  simp only [sbbRes, BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]

end KrakenRefinement.Sim.AluCarry
