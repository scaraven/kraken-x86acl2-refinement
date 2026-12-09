import KrakenRefinement.Sim.Forms.NarrowShift.Start
import KrakenRefinement.Sim.Forms.NarrowShift.Kraken
import KrakenRefinement.Model.Forms.NarrowShift.Spec
import KrakenRefinement.Sim.Forms.Narrow.Kraken
import KrakenRefinement.Sim.Forms.Rot816.Sim

/-!
# Stage S6 (`S_narrowShift`): the simulations of `sar` at 8 and 16 bits, `shl`/`shr` at 16 bits

Per count class (0, 1, 2 below the width, at least the width) the model's spec
(`Model/Forms/NarrowShift/Spec.lean`) and Kraken's successor (`Kraken.lean`) agree; both replace
the low 8 or 16 bits of the register (`mergeLow8_setWidth`, `mergeLow16_setWidth`). Flags Kraken
leaves undefined (AF; OF for counts other than 1; CF of `shl`/`shr` from the width on) are the
model's draws (`sim_wur_gpr`). The count is abstract (`c : ShiftCountExpr`, its masked value
`c6`), so the same simulation serves the immediate and the `cl` forms. `shl`/`shr` at 8 bits use
`shl8_sim`/`shr8_sim` of stage C2.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.NarrowShift
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Rot816
open KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.NarrowShift

/-! ## Bit facts -/

theorem sshiftRight_pred_lsb {w : Nat} (a : BitVec w) {n : Nat} (h1 : 1 ≤ n) (hn : n ≤ w) :
    (a.sshiftRight (n - 1)).getLsbD 0 = a.getLsbD (n - 1) := by
  rw [BitVec.getLsbD_sshiftRight]
  simp only [show n - 1 < w by omega, Nat.add_zero, ↓reduceIte]
  simp; omega

theorem sshiftRight_pred_lsb_big {w : Nat} (a : BitVec w) {n : Nat} (hw : 1 ≤ w) (hn : w ≤ n) :
    (a.sshiftRight (n - 1)).getLsbD 0 = a.msb := by
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h : n - 1 < w
  · simp only [Nat.add_zero, show n - 1 = w - 1 by omega]
    simp; omega
  · simp only [h, Nat.add_zero, ↓reduceIte]
    simp; omega

theorem shiftLeft_pred_msb16 (a : BitVec 16) {n : Nat} (h1 : 1 ≤ n) (h16 : n < 16) :
    (a <<< (n - 1)).msb = a.getLsbD (16 - n) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  simp only [show 16 - 1 - (n - 1) = 16 - n by omega]
  simp; omega

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (8- and 16-bit shifts). -/
local macro "wur_simpN" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags8, pzsFlags8, shiftFlags16, pzsFlags16, ofMask,
    afOfMask, afMask, cfAfOfMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- The model run for 8-bit group-2 operation `kd`: `write_user_rflags`, the register write
with the low byte replaced, `write_iptr`. -/
abbrev ShiftPre8 (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpecX kd 1 ((s.data.regs.get (.low d .W8)).setWidth 64) c6 f).run σ' =
      .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx
            (mergeLow8 (s.data.regs.get64 d) (res.setWidth 8)) rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

/-- The model run for 16-bit group-2 operation `kd`, the low word replaced. -/
abbrev ShiftPre16 (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpecX kd 2 ((s.data.regs.get (.low d .W16)).setWidth 64) c6 f).run σ' =
      .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx
            (mergeLow16 (s.data.regs.get64 d) (res.setWidth 16)) rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

theorem sar8_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre8 7 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W8 (.sar (.reg (.low d .W8)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 8) ∨
    8 ≤ c6.toNat) with h0 | h1 | ⟨h2, hw⟩ | hw
  · obtain ⟨hQ, hC⟩ := (sar8_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar8_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow8_setWidth]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar8_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar8_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar8_spec_mid _ c6 h2 hw f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8, sshiftRight_pred_lsb (w := 8) _ (by omega : 1 ≤ c6.toNat) (by omega)]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar8_spec_big _ c6 hw f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar8_eff_ge2 k aw d c s.data _ hc6 (by omega)).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [status_from_result8, sshiftRight_pred_lsb_big (w := 8) _ (by decide) hw]

theorem sar16_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre16 7 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W16 (.sar (.reg (.low d .W16)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 16) ∨
    16 ≤ c6.toNat) with h0 | h1 | ⟨h2, hw⟩ | hw
  · obtain ⟨hQ, hC⟩ := (sar16_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar16_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow16_setWidth]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar16_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar16_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar16_spec_mid _ c6 h2 hw f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16, sshiftRight_pred_lsb (w := 16) _ (by omega : 1 ≤ c6.toNat) (by omega)]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar16_spec_big _ c6 hw f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar16_eff_ge2 k aw d c s.data _ hc6 (by omega)).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16, sshiftRight_pred_lsb_big (w := 16) _ (by decide) hw]

theorem shl16_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre16 4 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W16 (.shl (.reg (.low d .W16)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 16) ∨
    16 ≤ c6.toNat) with h0 | h1 | ⟨h2, hw⟩ | hw
  · obtain ⟨hQ, hC⟩ := (shl16_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl16_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow16_setWidth]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl16_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl16_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16, bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl16_spec_mid _ c6 h2 hw f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl16_eff_mid k aw d c s.data _ hc6 h2 hw).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16, shiftLeft_pred_msb16 _ (by omega : 1 ≤ c6.toNat) hw]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shl16_spec_big _ c6 hw f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shl16_eff_big k aw d c s.data _ hc6 hw).1 hstep af cf o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16]

theorem shr16_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre16 5 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W16 (.shr (.reg (.low d .W16)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat < 16) ∨
    16 ≤ c6.toNat) with h0 | h1 | ⟨h2, hw⟩ | hw
  · obtain ⟨hQ, hC⟩ := (shr16_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr16_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow16_setWidth]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr16_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr16_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr16_spec_mid _ c6 h2 hw f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr16_eff_mid k aw d c s.data _ hc6 h2 hw).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shr16_spec_big _ c6 hw f)) ?_
    intro cf pf af zf sf o hW
    wur_simpN at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shr16_eff_big k aw d c s.data _ hc6 hw).1 hstep af cf o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16]

end Core

end KrakenRefinement.Sim.NarrowShift
