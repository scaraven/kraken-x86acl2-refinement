import KrakenRefinement.Sim.Forms.Narrow.RR
import KrakenRefinement.Sim.Forms.Rmw.Spec
import KrakenRefinement.Model.Lib.MovImm

/-!
# Stage S4 (read-modify-write): registers and operand size at every width

Stage E8's register correspondence `NCorr w r idx rex` (`Sim/Forms/Narrow/Regs.lean`) at `W32`
(`ncorr_32`: the model's `rgfi_size 4` and `write_rgfi_size 4`, which zero-extends, against
Kraken's `Reg64s.set` of a 32-bit register, which also zero-extends) and `W64` (`ncorr_64`), and
`ncorr_enc_all`, `select_size_all`, `setWidth_res_all`: E8's `ncorr_enc`, `select_size`,
`setWidth_res` at every width (REX.W set exactly at `W64`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.Rmw

variable [SailChoice]

theorem ncorr_32 (b : Reg64) {idx : BitVec 4} {rex : BitVec 8} (hidx : regOfIdx idx = b) :
    NCorr .W32 (.low b .W32) idx rex where
  read σ m hold := by
    change (rgfi_size (bits_of_int 4 4) idx rex).run σ = _
    rw [rgfi_size4_run idx rex σ, hidx]
    simp only [Reg.base] at hold
    rw [hold, get_low32]
  write σ m v hlog hold := by
    change (write_rgfi_size (bits_of_int 4 4) idx v rex).run σ = _
    rw [write_rgfi_size4_run idx v rex hlog, hidx]
    simp only [nmerge, Reg64s.set, Reg.base, get64_set64_self]

theorem ncorr_64 (b : Reg64) {idx : BitVec 4} {rex : BitVec 8} (hidx : regOfIdx idx = b) :
    NCorr .W64 (.low b .W64) idx rex where
  read σ m hold := by
    change (rgfi_size (bits_of_int 8 4) idx rex).run σ = _
    rw [rgfi_size8_run idx rex σ, hidx]
    simp only [Reg.base] at hold
    rw [hold, get_low64]
    rfl
  write σ m v hlog hold := by
    change (write_rgfi_size (bits_of_int 8 4) idx v rex).run σ = _
    rw [write_rgfi_size8_run idx v rex hlog, hidx]
    simp only [nmerge, Reg64s.set, Reg.base, get64_set64_self]
    rfl

/-- `ncorr_enc` at every width. -/
theorem ncorr_enc_all {w : Width} (r : Reg w) {rex : BitVec 8} {k : BitVec 2}
    (hbit : logbitp_bits (BitVec.toNatInt k) rex = decide (8 ≤ (Enc.regCode r).num))
    (hneed : (Enc.regCode r).needRex = true → rex ≠ 0#8)
    (hforbid : (Enc.regCode r).noRex = true → rex = 0#8) :
    NCorr w r (reg_index (BitVec.ofNat 3 (Enc.regCode r).num) rex k) rex := by
  cases w
  · exact ncorr_enc (.inl rfl) r hbit hneed hforbid
  · exact ncorr_enc (.inr rfl) r hbit hneed hforbid
  · cases r with
    | low b w32 =>
      change NCorr .W32 (.low b .W32) (reg_index (BitVec.ofNat 3 (Enc.regNum b)) rex k) rex
      simp only [Enc.regCode] at hbit
      exact ncorr_32 b (regIdx_bit (k := k) (rex := rex) b hbit).1
  · cases r with
    | low b w64 =>
      change NCorr .W64 (.low b .W64) (reg_index (BitVec.ofNat 3 (Enc.regNum b)) rex k) rex
      simp only [Enc.regCode] at hbit
      exact ncorr_64 b (regIdx_bit (k := k) (rex := rex) b hbit).1

/-- `select_size` at every width: REX.W exactly at `W64`, the `66` prefix exactly at `W16`. -/
theorem select_size_all {w : Width} {op : UInt8} (hbf : ByteFlag op w) {rex : BitVec 8}
    (hW : logbitp_bits 3 rex = decide (w = .W64)) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (0#1 == Sail.BitVec.truncate (0x01#8 &&& op.toBitVec) 1) rex
      false pf false false false).run σ = .ok ((wsz w : Nat) : Int) σ := by
  unfold ByteFlag at hbf
  cases w
  · rw [hbf]; rfl
  · exact select_size (.inr rfl) hbf (by simpa using hW) hopr σ
  · rw [hbf]
    simp [select_operand_size, in_64bit_mode, (by simpa using hW : logbitp_bits 3 rex = false),
      hopr, Enc.opsz, wsz]
  · rw [hbf]
    simp [select_operand_size, in_64bit_mode, (by simpa using hW : logbitp_bits 3 rex = true),
      wsz]

omit [SailChoice] in
theorem setWidth_res_all (w : Width) (v : BitVec w.bits) : (v.setWidth 64).setWidth w.bits = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := v.isLt
  cases w <;> simp only [Width.bits] at this ⊢ <;> omega

omit [SailChoice] in
theorem wsz_bits (w : Width) : 8 * wsz w = w.bits := by cases w <;> rfl

omit [SailChoice] in
theorem wsz_cases (w : Width) : wsz w = 1 ∨ wsz w = 2 ∨ wsz w = 4 ∨ wsz w = 8 := by
  cases w <;> simp [wsz]

end KrakenRefinement.Sim.Rmw
