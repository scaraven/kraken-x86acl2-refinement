import KrakenRefinement.Sim.Bridge.Basic

/-!
# Bridge library, part 2: general-purpose registers

* Kraken: `Reg64s.get64` after `Reg64s.set64`, and the 64-bit view `Reg64s.get (.low r .W64)`.
* `RegsAgree` after a GPR write on both sides (`RegsAgree.set`), or when neither side writes a
  GPR (`RegsAgree.keep`); writes of `rip`/`rflags` are transparent (`gprGet?_insert_rip`, ...).
* `regOfIdx_ofNat_regNum`: the model's register number of the encoder's `regNum r` is `r`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-! ## Kraken's register file -/

theorem get64_set64_self (m : Reg64s) (r : Reg64) (v : BitVec 64) : (m.set64 r v).get64 r = v := by
  cases r <;> simp [Reg64s.set64, Reg64s.get64]

theorem get64_set64_ne (m : Reg64s) {r q : Reg64} (v : BitVec 64) (h : r ≠ q) :
    (m.set64 r v).get64 q = m.get64 q := by
  cases r <;> cases q <;> first | exact absurd rfl h | rfl

theorem get_low64 (m : Reg64s) (r : Reg64) : m.get (.low r .W64) = m.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

theorem set_low64 (m : Reg64s) (r : Reg64) (v : BitVec 64) : m.set (.low r .W64) v = m.set64 r v :=
  rfl

/-! ## Model register files: GPR reads through non-GPR writes -/

theorem gpr_ne_rip (q : Reg64) : gpr q ≠ .rip := by cases q <;> decide
theorem gpr_ne_rflags (q : Reg64) : gpr q ≠ .rflags := by cases q <;> decide
theorem gpr_ne_zmms (q : Reg64) : gpr q ≠ .zmms := by cases q <;> decide

theorem gprGet?_insert_rip (m : RegFile) (v : BitVec 64) (q : Reg64) :
    gprGet? (m.insert .rip v) q = gprGet? m q :=
  gprGet?_insert_of_not_gpr m v gpr_ne_rip q

theorem gprGet?_insert_rflags (m : RegFile) (v : BitVec 32) (q : Reg64) :
    gprGet? (m.insert .rflags v) q = gprGet? m q :=
  gprGet?_insert_of_not_gpr m v gpr_ne_rflags q

theorem get?_zmms_gprSet (m : RegFile) (r : Reg64) (v : BitVec 64) :
    (gprSet m r v).get? .zmms = m.get? .zmms :=
  get?_gprSet_of_not_gpr m r v gpr_ne_zmms

/-! ## Encoder register numbers -/

theorem regOfIdx_ofNat_regNum (r : Reg64) : regOfIdx (BitVec.ofNat 4 (Enc.regNum r)) = r := by
  cases r <;> rfl

/-! ## `RegsAgree` -/

variable [SailChoice]

/-- Both sides write GPR `r` with `v`; everything else that the model register file shows for the
GPRs and `zmms` is as in `gprSet σ.regs r v`. -/
theorem RegsAgree.set {d d' : MachineData} {σ σ' : XState} (h : RegsAgree d σ) (r : Reg64)
    (v : BitVec 64) (hd : d'.regs = d.regs.set64 r v) (hz : d'.zmms = d.zmms)
    (hg : ∀ q, gprGet? σ'.regs q = gprGet? (gprSet σ.regs r v) q)
    (hzm : σ'.regs.get? .zmms = σ.regs.get? .zmms) : RegsAgree d' σ' := by
  refine ⟨fun q => ?_, by rw [hzm, hz]; exact h.2⟩
  rw [hg, hd]
  by_cases hq : r = q
  · subst hq; rw [gprGet?_gprSet_self, get64_set64_self]
  · rw [gprGet?_gprSet_ne _ _ hq, get64_set64_ne _ _ hq]; exact h.1 q

/-- Neither side writes a GPR or `zmms`. -/
theorem RegsAgree.keep {d d' : MachineData} {σ σ' : XState} (h : RegsAgree d σ)
    (hd : d'.regs = d.regs) (hz : d'.zmms = d.zmms) (hg : ∀ q, gprGet? σ'.regs q = gprGet? σ.regs q)
    (hzm : σ'.regs.get? .zmms = σ.regs.get? .zmms) : RegsAgree d' σ' :=
  ⟨fun q => by rw [hg, hd]; exact h.1 q, by rw [hzm, hz]; exact h.2⟩

end KrakenRefinement.Sim
