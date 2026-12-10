import KrakenRefinement.Sim.Forms.Rot816.Sim
import KrakenRefinement.Model.Forms.Rot816.SpecAll

/-!
# Stage P4 (round 4): the 8- and 16-bit `rol`, `ror`, `rcl`, `rcr` simulation at every count

`*_sim_all` are stage E7's `*_sim` (`Sim/Forms/Rot816/Sim.lean`) without the count bound `hb`:
with the I-6 translator fix the model's spec at a count from 2 is the rotation by that count at
every count (`Model/Forms/Rot816/SpecAll.lean`), which is Kraken's successor. The count
expression `c` is any (`imm8` or `cl`); the start lemmas give `c6` as its masked value.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2

namespace KrakenRefinement.Sim.Rot816

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (rotate flags). -/
local macro "wur_simp816" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [ofMask, Mk_rflagsbits, _update_rflagsbits_cf,
    _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same, getLsbD_bool_to_bits,
    BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl, Bool.true_eq_false,
    false_implies, forall_const, true_and, and_true] at $h:ident))

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- `rol8_sim` at every count. -/
theorem rol8_sim_all (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre8X 0 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W8 (.rol (.reg (.low d .W8)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rol8_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol8_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow8_setWidth]
  · obtain ⟨hQ, hC⟩ := (rol8_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol8_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [hfp, hfa, hfz, hfs, rotateLeft_one_lsbN (by decide : 2 ≤ 8), bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol8_spec_ge2_all _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rol8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [hfp, hfa, hfz, hfs]

/-- `ror8_sim` at every count. -/
theorem ror8_sim_all (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre8X 1 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W8 (.ror (.reg (.low d .W8)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (ror8_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror8_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow8_setWidth]
  · obtain ⟨hQ, hC⟩ := (ror8_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror8_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [hfp, hfa, hfz, hfs, rotateRight_one_pen _ (by decide : 2 ≤ 8)]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror8_spec_ge2_all _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (ror8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [hfp, hfa, hfz, hfs]

/-- `rcl8_sim` at every count. -/
theorem rcl8_sim_all (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre8X 2 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W8 (.rcl (.reg (.low d .W8)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rcl8_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl8_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow8_setWidth]
  · obtain ⟨hQ, hC⟩ := (rcl8_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl8_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rclT8, hfc, mergeLow8_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, take_eq_setWidth, rclT8,
      rclK_one_msbN (by decide : 2 ≤ 8), rclK8]
      rw [bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl8_spec_ge2_all _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcl8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rclT8, hfc, mergeLow8_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT8]

/-- `rcr8_sim` at every count. -/
theorem rcr8_sim_all (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre8X 3 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W8 (.rcr (.reg (.low d .W8)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rcr8_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr8_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow8_setWidth]
  · obtain ⟨hQ, hC⟩ := (rcr8_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr8_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rcrT8, hfc, mergeLow8_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, take_eq_setWidth, rcrT8,
      rcrK_one_penN (by decide : 2 ≤ 8)]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr8_spec_ge2_all _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcr8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rcrT8, hfc, mergeLow8_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT8]


/-- `rol16_sim` at every count. -/
theorem rol16_sim_all (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre16X 0 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W16 (.rol (.reg (.low d .W16)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rol16_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol16_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow16_setWidth]
  · obtain ⟨hQ, hC⟩ := (rol16_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol16_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [hfp, hfa, hfz, hfs, rotateLeft_one_lsbN (by decide : 2 ≤ 16), bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol16_spec_ge2_all _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rol16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [hfp, hfa, hfz, hfs]

/-- `ror16_sim` at every count. -/
theorem ror16_sim_all (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre16X 1 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W16 (.ror (.reg (.low d .W16)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (ror16_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror16_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow16_setWidth]
  · obtain ⟨hQ, hC⟩ := (ror16_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror16_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [hfp, hfa, hfz, hfs, rotateRight_one_pen _ (by decide : 2 ≤ 16)]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror16_spec_ge2_all _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (ror16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [hfp, hfa, hfz, hfs]

/-- `rcl16_sim` at every count. -/
theorem rcl16_sim_all (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre16X 2 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W16 (.rcl (.reg (.low d .W16)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rcl16_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl16_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow16_setWidth]
  · obtain ⟨hQ, hC⟩ := (rcl16_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl16_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rclT16, hfc, mergeLow16_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, take_eq_setWidth, rclT16,
      rclK_one_msbN (by decide : 2 ≤ 16), rclK16]
      rw [bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl16_spec_ge2_all _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcl16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rclT16, hfc, mergeLow16_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT16]

/-- `rcr16_sim` at every count. -/
theorem rcr16_sim_all (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre16X 3 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W16 (.rcr (.reg (.low d .W16)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rcr16_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr16_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow16_setWidth]
  · obtain ⟨hQ, hC⟩ := (rcr16_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr16_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rcrT16, hfc, mergeLow16_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, take_eq_setWidth, rcrT16,
      rcrK_one_penN (by decide : 2 ≤ 16)]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr16_spec_ge2_all _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcr16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rcrT16, hfc, mergeLow16_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT16]


end Core

end KrakenRefinement.Sim.Rot816
