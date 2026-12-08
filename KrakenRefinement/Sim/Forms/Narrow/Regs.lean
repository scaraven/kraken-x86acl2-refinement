import KrakenRefinement.Sim.Forms.Narrow.Flags
import KrakenRefinement.Sim.Forms.NarrowMem.TwoByte

/-!
# Stage E8 (`Narrow`): Kraken's narrow registers against the model's register number and REX

`NCorr w r idx rex`: at operand size `wsz w`, the model's register read `rgfi_size` of number
`idx` under REX value `rex` is Kraken's read of `r` (zero-extended), and the model's write
`write_rgfi_size` is Kraken's write of `r` (`nmerge`, into the base register), whenever the model's
base register holds Kraken's value. Instances: the low byte (`ncorr_low8`), `ah`..`bh`
(`ncorr_high8`, no REX byte), the low 16 bits (`ncorr_16`).

`ncorr_enc`: the register field the encoder writes for `r` (`Enc.regCode r`), with the REX bit the
encoder sets and its REX constraints (`needRex`: some REX byte; `noRex`: none), names `r`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Narrow

variable [SailChoice]

/-- The model's register `idx` under REX value `rex`, at operand size `wsz w`, is Kraken's `r`. -/
structure NCorr (w : Width) (r : Reg w) (idx : BitVec 4) (rex : BitVec 8) : Prop where
  read : ∀ (σ : XState) (m : Reg64s), gprGet? σ.regs r.base = some (m.get64 r.base) →
    (rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4) idx rex).run σ = .ok ((m.get r).setWidth 64) σ
  write : ∀ (σ : XState) (m : Reg64s) (v : BitVec 64),
    σ.regs.get? .log_register_writes = some false →
    gprGet? σ.regs r.base = some (m.get64 r.base) →
    (write_rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4) idx v rex).run σ =
      .ok () { σ with regs := gprSet σ.regs r.base (nmerge m r (v.setWidth w.bits)) }

theorem ncorr_low8 (b : Reg64) {idx : BitVec 4} {rex : BitVec 8} (hidx : regOfIdx idx = b)
    (hi : rex ≠ 0#8 ∨ idx.toNat < 4) : NCorr .W8 (.low b .W8) idx rex where
  read σ m hold := by
    change (rgfi_size (bits_of_int 1 4) idx rex).run σ = _
    rw [rgfi_size1_low_run idx rex σ hi, hidx]
    simp only [Reg.base] at hold
    rw [hold, get_low8]
  write σ m v hlog hold := by
    change (write_rgfi_size (bits_of_int 1 4) idx v rex).run σ = _
    simp only [Reg.base] at hold ⊢
    rw [← hidx] at hold
    rw [write_rgfi_size1_run idx v rex hlog hi hold, hidx, nmerge_low8]

theorem ncorr_16 (b : Reg64) {idx : BitVec 4} {rex : BitVec 8} (hidx : regOfIdx idx = b) :
    NCorr .W16 (.low b .W16) idx rex where
  read σ m hold := by
    change (rgfi_size (bits_of_int 2 4) idx rex).run σ = _
    rw [rgfi_size2_run idx rex σ, hidx]
    simp only [Reg.base] at hold
    rw [hold, get_low16]
  write σ m v hlog hold := by
    change (write_rgfi_size (bits_of_int 2 4) idx v rex).run σ = _
    simp only [Reg.base] at hold ⊢
    rw [← hidx] at hold
    rw [write_rgfi_size2_run idx v rex hlog hold, hidx, nmerge_low16]

theorem ncorr_high8 (r : Reg .W8) (hr : r = .ah ∨ r = .ch ∨ r = .dh ∨ r = .bh) {idx : BitVec 4}
    (h4 : 4 ≤ idx.toNat) (hidx : regOfIdx (idx - 4#4) = r.base) : NCorr .W8 r idx 0#8 where
  read σ m hold := by
    change (rgfi_size (bits_of_int 1 4) idx 0#8).run σ = _
    rw [rgfi_size1_high_run idx σ h4, hidx, hold, get_high m r hr]
  write σ m v hlog hold := by
    change (write_rgfi_size (bits_of_int 1 4) idx v 0#8).run σ = _
    rw [← hidx] at hold
    rw [write_rgfi_size1_high_run idx v hlog h4 hold, hidx, nmerge_high m r hr]

omit [SailChoice] in
theorem logbitp_zero (k : Int) : logbitp_bits k (0#8) = false := by
  unfold logbitp_bits
  split
  · have h0 : ∀ i : Nat, (0#8)[i]! = false := by
      intro i
      by_cases hi : i < 8
      · rw [getElem!_pos (0#8) i hi]; simp
      · rw [getElem!_neg (0#8) i hi]; rfl
    simp [BitVec.access, h0]
  · rfl

theorem ncorr_enc {w : Width} (hw : Narrow w) (r : Reg w) {rex : BitVec 8} {k : BitVec 2}
    (hbit : logbitp_bits (BitVec.toNatInt k) rex = decide (8 ≤ (Enc.regCode r).num))
    (hneed : (Enc.regCode r).needRex = true → rex ≠ 0#8)
    (hforbid : (Enc.regCode r).noRex = true → rex = 0#8) :
    NCorr w r (reg_index (BitVec.ofNat 3 (Enc.regCode r).num) rex k) rex := by
  rcases hw with rfl | rfl
  · cases r with
    | low b w8 =>
      change NCorr .W8 (.low b .W8) (reg_index (BitVec.ofNat 3 (Enc.regNum b)) rex k) rex
      simp only [Enc.regCode] at hbit hneed
      obtain ⟨hy, hidx⟩ := regIdx_bit (k := k) (rex := rex) b hbit
      refine ncorr_low8 b hy ?_
      rw [hidx]
      by_cases h8 : 8 ≤ Enc.regNum b
      · left; rintro rfl
        rw [logbitp_zero] at hbit
        simp [h8] at hbit
      · by_cases h4 : 4 ≤ Enc.regNum b
        · exact .inl (hneed (by simp [h4]; omega))
        · right
          simp only [BitVec.toNat_ofNat]
          omega
    | ah =>
      have h0 := hforbid rfl
      subst h0
      refine ncorr_high8 .ah (.inl rfl) ?_ ?_ <;>
        · unfold reg_index; rw [hbit]; decide
    | ch =>
      have h0 := hforbid rfl
      subst h0
      refine ncorr_high8 .ch (.inr (.inl rfl)) ?_ ?_ <;>
        · unfold reg_index; rw [hbit]; decide
    | dh =>
      have h0 := hforbid rfl
      subst h0
      refine ncorr_high8 .dh (.inr (.inr (.inl rfl))) ?_ ?_ <;>
        · unfold reg_index; rw [hbit]; decide
    | bh =>
      have h0 := hforbid rfl
      subst h0
      refine ncorr_high8 .bh (.inr (.inr (.inr rfl))) ?_ ?_ <;>
        · unfold reg_index; rw [hbit]; decide
  · cases r with
    | low b w16 =>
      change NCorr .W16 (.low b .W16) (reg_index (BitVec.ofNat 3 (Enc.regNum b)) rex k) rex
      simp only [Enc.regCode] at hbit
      obtain ⟨hy, -⟩ := regIdx_bit (k := k) (rex := rex) b hbit
      exact ncorr_16 b hy

end KrakenRefinement.Sim.Narrow
