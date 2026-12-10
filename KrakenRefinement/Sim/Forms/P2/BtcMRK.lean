import KrakenRefinement.Sim.Forms.T4.BtcMK

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Sim.P2

/-- Kraken's word address of `btc [A], r` on an integer offset `y`: `A` plus `y` floor-divided by
the width, times the width in bytes (modulo `2 ^ 64`). -/
def btcWord' (A : BitVec 64) (w : Width) (y : Int) : BitVec 64 :=
  A + BitVec.ofInt 64 (y.fdiv w.bits * w.bytes)

section Kraken
variable [Host]

/-- Kraken's word address of `btc [A], r` (bit-string addressing), `btcWord'` at the offset
register `y` read as signed. -/
def btcWord (A : BitVec 64) {w : Width} (y : BitVec w.bits) : BitVec 64 :=
  btcWord' A w y.toInt

/-- Kraken's `btc [A], r`: load the word at `btcWord A y` (`y` the offset register), then for
every status the store of the word with bit `y mod w` complemented. -/
theorem btcmr_all (k : Nat) (w : Width) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
    (r : Reg w) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (.btc (.mem ⟨some (.reg b), ix, e⟩)
      (.regOrMem (.reg r)))) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (btcWord (kA k dat.regs b ix e) (dat.regs.get r)) w.bytes =
        some bs ∧
      ∀ st : StatusFlags,
        ({ dat with status := { st with
            cf := (BitVec.ofInt w.bits (Int.ofBytes bs)).getLsbD
              ((dat.regs.get r).toInt.fmod w.bits).toNat,
            zf := dat.status.zf } }.store (btcWord (kA k dat.regs b ix e) (dat.regs.get r)) (w := w)
          (BitVec.ofInt w.bits (Int.ofBytes bs) ^^^
            (BitVec.ofNat w.bits 1 <<< ((dat.regs.get r).toInt.fmod w.bits).toNat))
          fun d' => .done ⟨d', nxt k⟩).All P := by
  replace h := instrEffect_op h
  simp only [Operation.interp, Operand.interp, RegOrMem.interp] at h
  obtain ⟨bs, hl, h⟩ := loadW_all h
  refine ⟨bs, hl, fun st => ?_⟩
  simp only [Effects.All] at h
  obtain ⟨⟨bs', hl'⟩, h⟩ := storeW_all (h st)
  exact storeW_intro hl' h

end Kraken

/-! ## Bit-string address arithmetic -/

/-- The bit of the word: `y mod w` (floor modulo) as a natural number. -/
def btcBit (w : Width) (y : Int) : Nat := (y.fmod w.bits).toNat

theorem btcBit_lt (w : Width) (y : Int) : btcBit w y < w.bits := by
  have := Int.fmod_eq_emod_of_nonneg y (b := (w.bits : Int)) (by omega)
  simp only [btcBit, this]
  cases w <;> simp <;> omega

/-- The model's byte address `A + floor(y / 8)` is Kraken's word address
`A + floor(y / w) * (w / 8)` plus the byte `btcBit w y / 8` of the word (modulo `2 ^ 64`). -/
theorem btc_byte_addr (A : BitVec 64) (w : Width) (y : Int) :
    BitVec.ofInt 64 (A.toInt + y / 8) =
      btcWord' A w y + BitVec.ofNat 64 (btcBit w y / 8) := by
  have e : y / 8 = y.fdiv w.bits * w.bytes + ((btcBit w y / 8 : Nat) : Int) := by
    simp only [btcBit, Int.fdiv_eq_ediv_of_nonneg y (b := (w.bits : Int)) (by omega),
      Int.fmod_eq_emod_of_nonneg y (b := (w.bits : Int)) (by omega)]
    cases w <;> simp <;> omega
  rw [e, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_natCast, btcWord', BitVec.add_assoc]

/-- The model's bit within the byte, `y mod 8`, is bit `btcBit w y mod 8`. -/
theorem btc_byte_bit (w : Width) (y : Int) : (y % 8).toNat = btcBit w y % 8 := by
  simp only [btcBit, Int.fmod_eq_emod_of_nonneg y (b := (w.bits : Int)) (by omega)]
  cases w <;> simp <;> omega

/-- A canonical model byte address is in the signed 64-bit range as an integer sum (so the
model's `signed_byte_p` check passes), when the offset is at most 64 bits wide. -/
theorem btc_byte_range (A : BitVec 64) (y : Int) (hy : -(2 ^ 63 : Int) ≤ y ∧ y < 2 ^ 63)
    (hc : Canonical (BitVec.ofInt 64 (A.toInt + y / 8))) :
    -(2 ^ 63 : Int) ≤ A.toInt + y / 8 ∧ A.toInt + y / 8 < 2 ^ 63 := by
  have h1 := (Model.canonical_iff _).1 hc
  rw [BitVec.toInt_ofInt] at h1
  have h2 := A.toInt_lt
  have h3 := A.le_toInt
  simp only [Int.bmod] at h1
  generalize A.toInt = a at *
  split at h1 <;> omega

end KrakenRefinement.Sim.P2
