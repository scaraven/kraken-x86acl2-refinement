import KrakenRefinement.Manual.Sim.Common
import KrakenRefinement.Sim.Forms.Sse.Move

/-!
# Stage U2: the manual handlers' register-file updates in Kraken's terms

`zmmAt` and `setZero`/`setLegacy` (`Manual/Exec.lean`) on the model's vector `zmmVec z`, at the
register number of a Kraken register, are Kraken's `get512` and `set512`.
-/

open Sail Out
open KrakenRefinement.Model KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Manual

theorem toNat_ofNat5_mmNum (a : RegMm) : (BitVec.ofNat 5 (Enc.mmNum a)).toNat = mmIdx a := by
  cases a <;> rfl

theorem zmmAt_zmmVec (z : RegZmms) (a : RegMm) :
    zmmAt (zmmVec z) (BitVec.ofNat 5 (Enc.mmNum a)) = z.get512 a := by
  simp only [zmmAt, toNat_ofNat5_mmNum, getElem_zmmVec]

theorem setZero_zmmVec {n : Nat} (z : RegZmms) (a : RegMm) (v : BitVec n) :
    setZero (zmmVec z) (BitVec.ofNat 5 (Enc.mmNum a)) v = zmmVec (z.set512 a (v.setWidth 512)) := by
  simp only [setZero, toNat_ofNat5_mmNum, zmmVec_set512]

theorem setLegacy_zmmVec (z : RegZmms) (a : RegMm) (v : BitVec 128) :
    setLegacy (zmmVec z) (BitVec.ofNat 5 (Enc.mmNum a)) v =
      zmmVec (z.set512 a ((z.get512 a).replaceLow v)) := by
  simp only [setLegacy, zmmAt_zmmVec, toNat_ofNat5_mmNum, zmmVec_set512]
  refine congrArg (fun t : BitVec 512 => (zmmVec z).set (mmIdx a) t (mmIdx_lt a)) ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.append_eq]
  by_cases h : i < 128
  · simp [h, hi]
  · simp [h, hi, show 128 + (i - 128) = i by omega, show i - 128 < 384 by omega]

/-- Kraken's `take` of a register is the low bits. -/
theorem take_eq_extractLsb' {n : Nat} (x : BitVec n) (m : Nat) : x.take m = x.extractLsb' 0 m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, hi]

end KrakenRefinement.Manual
