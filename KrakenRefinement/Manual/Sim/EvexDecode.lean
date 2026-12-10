import KrakenRefinement.Manual.Sim.Common
import KrakenRefinement.Encoder.Vex

/-!
# Stage U2: `decodeM` on the encoder's EVEX bytes

`Enc.evexRR map pp LL opc reg rm vvvv` (`Encoder/Vex.lean`) is `62 P0 P1 P2 opc ModRM`; the field
lemmas read back, by `decide` over every value, what `decodeEvex` (`Manual/Decode.lean`) extracts
from each byte: the map, `pp`, `L'L`, the reserved bits, and the 5-bit register numbers of
ModRM.reg (with R̄ and R̄'), ModRM.rm (with B̄ and X̄) and `vvvv` (with V̄').
-/

namespace KrakenRefinement.Manual

/-- EVEX P0 as `Enc.evexRR` builds it. -/
def evP0 (reg rm map : Nat) : UInt8 :=
  UInt8.ofNat ((if reg / 8 % 2 == 1 then 0 else 0x80) + (if rm / 16 % 2 == 1 then 0 else 0x40) +
    (if rm / 8 % 2 == 1 then 0 else 0x20) + (if reg / 16 % 2 == 1 then 0 else 0x10) + map)

/-- EVEX P1 as `Enc.evexRR` builds it (W = 0). -/
def evP1 (vvvv pp : Nat) : UInt8 := UInt8.ofNat ((15 - vvvv % 16) * 8 + 4 + pp)

/-- EVEX P2 as `Enc.evexRR` builds it (z = 0, b = 0, aaa = 000). -/
def evP2 (LL vvvv : Nat) : UInt8 :=
  UInt8.ofNat (LL * 0x20 + (if vvvv / 16 % 2 == 1 then 0 else 8))

theorem evexRR_eq (map pp LL : Nat) (opc : UInt8) (reg rm vvvv : Nat) :
    Enc.evexRR map pp LL opc reg rm vvvv =
      [0x62, evP0 reg rm map, evP1 vvvv pp, evP2 LL vvvv, opc, Enc.modrm 3 reg rm] := rfl

theorem evP0_dec (reg rm map : Nat) (hr : reg < 32) (hm : rm < 32) (hmap : map = 1 ∨ map = 3) :
    (evP0 reg rm map).toBitVec.extractLsb' 2 2 = 0 ∧
    (evP0 reg rm map).toBitVec.extractLsb' 0 2 = BitVec.ofNat 2 map ∧
    regNum (!(evP0 reg rm map).toBitVec.getLsbD 4) (!(evP0 reg rm map).toBitVec.getLsbD 7)
      (regOf (Enc.modrm 3 reg rm).toBitVec) = BitVec.ofNat 5 reg ∧
    regNum (!(evP0 reg rm map).toBitVec.getLsbD 6) (!(evP0 reg rm map).toBitVec.getLsbD 5)
      (rmOf (Enc.modrm 3 reg rm).toBitVec) = BitVec.ofNat 5 rm := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 32, a.val = reg := ⟨⟨reg, hr⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin 32, b.val = rm := ⟨⟨rm, hm⟩, rfl⟩
  rcases hmap with rfl | rfl <;> revert a b <;> decide

theorem modrm3_dec (reg rm : Nat) (hr : reg < 32) (hm : rm < 32) :
    modOf (Enc.modrm 3 reg rm).toBitVec = 3 ∧
    regOf (Enc.modrm 3 reg rm).toBitVec = BitVec.ofNat 3 reg := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 32, a.val = reg := ⟨⟨reg, hr⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin 32, b.val = rm := ⟨⟨rm, hm⟩, rfl⟩
  revert a b; decide

theorem evP1_dec (vvvv pp : Nat) (hv : vvvv < 32) (hp : pp < 4) :
    (evP1 vvvv pp).toBitVec.getLsbD 2 = true ∧ (evP1 vvvv pp).toBitVec.getLsbD 7 = false ∧
    (evP1 vvvv pp).toBitVec.extractLsb' 0 2 = BitVec.ofNat 2 pp ∧
    (evP1 vvvv pp).toBitVec.extractLsb' 3 4 = BitVec.ofNat 4 (15 - vvvv % 16) := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 32, a.val = vvvv := ⟨⟨vvvv, hv⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 4, q.val = pp := ⟨⟨pp, hp⟩, rfl⟩
  revert a q; decide

theorem evP2_dec (LL vvvv : Nat) (hl : LL < 3) (hv : vvvv < 32) :
    (evP2 LL vvvv).toBitVec.getLsbD 7 = false ∧ (evP2 LL vvvv).toBitVec.getLsbD 4 = false ∧
    (evP2 LL vvvv).toBitVec.extractLsb' 0 3 = 0 ∧
    (evP2 LL vvvv).toBitVec.extractLsb' 5 2 = BitVec.ofNat 2 LL ∧
    (BitVec.ofBool (!(evP2 LL vvvv).toBitVec.getLsbD 3) ++
      ~~~(BitVec.ofNat 4 (15 - vvvv % 16)) : BitVec 5) = BitVec.ofNat 5 vvvv := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 32, a.val = vvvv := ⟨⟨vvvv, hv⟩, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val = LL := ⟨⟨LL, hl⟩, rfl⟩
  revert a l; decide

end KrakenRefinement.Manual
