import KrakenRefinement.Sim.Bridge.Basic

/-!
# Bridge library, part 3: status flags

* `FlagsAgree.keep`: neither side changes rflags or Kraken's flags.
* `FlagsAgree.add`: the model's `addFlags x y f` (Model/Forms/AddFlags) against Kraken's
  `StatusFlags.from_result` for `add` with source `y` and destination `x`, all six status flags
  and DF. PF goes through `cpop8_eq_bitCount` (Kraken's `cpop_` of the low byte is the model's
  `bitCount`, Model/Parity).
* `ccHolds_ccNum`: the model's SDM condition table (`ccHolds`, Model/Forms/Jcc) at the encoder's
  condition number is Kraken's `CondCode.interp` on flags that agree, for all 16 conditions.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Reading a one-bit rflags field after writing it -/

theorem getLsbD_update_bit_same (v : BitVec 32) {i : Nat} (hi : i < 32) (x : BitVec (i - i + 1)) :
    (Sail.BitVec.updateSubrange v i i x).getLsbD i = x.getLsbD 0 := by
  rw [Sail.BitVec.updateSubrange, getLsbD_updateSubrange']
  simp [hi]

theorem getLsbD_bool_to_bits (b : Bool) : (bool_to_bits b).getLsbD 0 = b := by
  cases b <;> rfl

/-! ## PF: Kraken's popcount of the low byte is the model's `bitCount` -/

theorem bitCount_eq (n : Nat) : bitCount n = n % 2 + bitCount (n / 2) := by
  rw [bitCount]
  by_cases h : n = 0
  · subst h; simp [bitCount]
  · simp [h]

theorem toNat_getLsbD (x : BitVec 8) (i : Nat) : (x.getLsbD i).toNat = x.toNat / 2 ^ i % 2 := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x.toNat / 2 ^ i % 2 = 1 <;> simp [h] <;> omega

theorem bitCount_lt256 {n : Nat} (hn : n < 256) : bitCount n = n % 2 + n / 2 % 2 + n / 4 % 2 +
    n / 8 % 2 + n / 16 % 2 + n / 32 % 2 + n / 64 % 2 + n / 128 % 2 := by
  have h0 : bitCount 0 = 0 := by simp [bitCount]
  rw [bitCount_eq n, bitCount_eq (n / 2), bitCount_eq (n / 2 / 2), bitCount_eq (n / 2 / 2 / 2),
    bitCount_eq (n / 2 / 2 / 2 / 2), bitCount_eq (n / 2 / 2 / 2 / 2 / 2),
    bitCount_eq (n / 2 / 2 / 2 / 2 / 2 / 2), bitCount_eq (n / 2 / 2 / 2 / 2 / 2 / 2 / 2),
    show n / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 = 0 by omega, h0]
  simp only [Nat.div_div_eq_div_mul]
  omega

theorem cpop8_eq_bitCount (x : BitVec 8) : BitVec.cpopNatRec_ x 8 0 = bitCount x.toNat := by
  rw [bitCount_lt256 x.isLt]
  simp only [BitVec.cpopNatRec_, toNat_getLsbD, Nat.reducePow, Nat.div_one]
  omega

theorem bitCount_lt256_le (n : Nat) (hn : n < 256) : bitCount n < 256 := by
  rw [bitCount_lt256 hn]; omega

/-- Kraken's PF of a 64-bit result is the model's. -/
theorem pf_eq (v : BitVec 64) :
    ((v.take 8).cpop_ % 2 == BitVec.zero _) = (bitCount (v.toNat % 256) % 2 == 0) := by
  have e : (v.take 8).toNat = v.toNat % 256 := by
    simp [BitVec.take, BitVec.extractLsb'_toNat]
  have hc := cpop8_eq_bitCount (v.take 8)
  rw [e] at hc
  have hle : bitCount (v.toNat % 256) < 256 := bitCount_lt256_le _ (by omega)
  simp only [BitVec.cpop_, hc, BitVec.zero, Bool.beq_eq_decide_eq]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hle] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hle, h]

/-! ## `FlagsAgree` -/

variable [SailChoice]

theorem FlagsAgree.keep {d d' : MachineData} {σ σ' : XState} (h : FlagsAgree d σ)
    (hs : d'.status = d.status) (hdf : d'.df = d.df)
    (hf : σ'.regs.get? .rflags = σ.regs.get? .rflags) : FlagsAgree d' σ' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, hf ▸ h1, hs ▸ hdf ▸ h2⟩

omit [SailChoice] in
/-- The six status bits and DF of `addFlags x y f`. -/
theorem addFlags_bits (x y : BitVec 64) (f : BitVec 32) :
    (addFlags x y f)[0] = ((x + y).toNat != x.toNat + y.toNat) ∧
    (addFlags x y f)[2] = (bitCount ((x + y).toNat % 256) % 2 == 0) ∧
    (addFlags x y f)[4] = ((x + y).toNat % 16 != x.toNat % 16 + y.toNat % 16) ∧
    (addFlags x y f)[6] = (x + y == 0) ∧ (addFlags x y f)[7] = (x + y).msb ∧
    (addFlags x y f)[11] = ((x + y).toInt != x.toInt + y.toInt) ∧
    (addFlags x y f)[10] = f[10] := by
  simp only [← BitVec.getLsbD_eq_getElem, addFlags, _update_rflagsbits_cf, _update_rflagsbits_pf,
    _update_rflagsbits_af, _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp (disch := decide) only [getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits]

/-- `add` with source `y` and destination `x`: Kraken's flags (`a = y`, `b = x` in
`Operation.interp`) agree with the model's `addFlags x y f`; DF is kept. -/
theorem FlagsAgree.add {d d' : MachineData} {σ σ' : XState} (h : FlagsAgree d σ) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (x y : BitVec 64)
    (hf' : σ'.regs.get? .rflags = some (addFlags x y f))
    (hs : d'.status = StatusFlags.from_result (y + x) {
      cf := (y + x).unsigned != y.unsigned + x.unsigned
      af := ((y + x).take 4).unsigned != (y.take 4).unsigned + (x.take 4).unsigned,
      of := (y + x).signed != y.signed + x.signed })
    (hdf : d'.df = d.df) : FlagsAgree d' σ' := by
  obtain ⟨g, hg, -, -, -, -, -, -, h10⟩ := h
  rw [hf] at hg; cases hg
  obtain ⟨b0, b2, b4, b6, b7, b11, b10⟩ := addFlags_bits x y f
  refine ⟨_, hf', ?_⟩
  rw [hs, hdf, b0, b2, b4, b6, b7, b11, b10, h10, BitVec.add_comm y x]
  simp only [StatusFlags.from_result, pf_eq]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega
  · rfl
  · rw [Int.add_comm y.toInt]

/-! ## Conditions -/

/-- The model's SDM condition table at the encoder's condition number is Kraken's
`CondCode.interp` on agreeing flags, for all 16 conditions. -/
theorem ccHolds_ccNum (cc : CondCode) {d : MachineData} {σ : XState} (h : FlagsAgree d σ)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    ccHolds (BitVec.ofNat 4 (Enc.ccNum cc)) f = cc.interp d.status := by
  obtain ⟨g, hg, h0, h2, -, h6, h7, h11, -⟩ := h
  rw [hf] at hg; cases hg
  simp only [BitVec.getLsbD_eq_getElem (by decide : 0 < 32), BitVec.getLsbD_eq_getElem (by decide : 2 < 32),
    BitVec.getLsbD_eq_getElem (by decide : 6 < 32), BitVec.getLsbD_eq_getElem (by decide : 7 < 32),
    BitVec.getLsbD_eq_getElem (by decide : 11 < 32), ccHolds, h0, h2, h6, h7, h11]
  cases cc <;> first | rfl | exact Bool.or_comm _ _

end KrakenRefinement.Sim
