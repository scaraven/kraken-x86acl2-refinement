import KrakenRefinement.Sim.Forms.Shift2.Kraken64

/-!
# Stage E3 (`S_shift2`): `sar`, `ror`, `rcl`, `rcr` on a 64-bit register, the simulation

Per count class (0, 1, at least 2) the model's spec (`Spec64.lean`) and Kraken's successor
(`Kraken64.lean`) agree; flags Kraken leaves undefined are the model's draws (`sim_wur_gpr`).
The bit facts that link the two (`sshiftRight_lsb`, `rotateRight_one_62`, `rclK_one_msb`,
`rcrK_one_62`, `take_eq_setWidth`) are below.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

/-! ## Bit facts -/

theorem sshiftRight_lsb {w : Nat} (a : BitVec w) (m : Nat) (hm : m < w) :
    (a.sshiftRight m).getLsbD 0 = a.getLsbD m := by
  rw [BitVec.getLsbD_sshiftRight]
  simp only [Nat.add_zero, hm, ↓reduceIte, show ¬ w ≤ 0 by omega, decide_false, Bool.not_false,
    Bool.true_and]

theorem appendCF_lo {w : Nat} (cf : Bool) (a : BitVec w) (i : Nat) (hi : i < w) :
    (BitVec.ofBool cf ++ a).getLsbD i = a.getLsbD i := by
  rw [BitVec.getLsbD_append]; simp [hi]

theorem appendCF_hi {w : Nat} (cf : Bool) (a : BitVec w) :
    (BitVec.ofBool cf ++ a).getLsbD w = cf := by
  rw [BitVec.getLsbD_append]; simp

theorem rotateRight_one_pen {w : Nat} (a : BitVec w) (hw : 2 ≤ w) :
    (a.rotateRight 1).getLsbD (w - 2) = a.msb := by
  rw [BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last]
  simp only [Nat.mod_eq_of_lt (show 1 < w by omega)]
  split <;> first | omega | (congr 1; omega)

theorem take_eq_setWidth {w : Nat} (t : BitVec w) (n : Nat) : t.take n = t.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, hi]

theorem rclK_one_msb (cf : Bool) (a : BitVec 64) : (rclK cf a 1).msb = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_rotateLeft]
  split
  · omega
  · exact appendCF_lo cf a 63 (by decide)

theorem rcrK_one_62 (cf : Bool) (a : BitVec 64) :
    ((rcrK cf a 1).setWidth 64).getLsbD 62 = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateRight]
  split
  · exact appendCF_lo cf a 63 (by decide)
  · omega

theorem rcrK_one_msb (cf : Bool) (a : BitVec 64) :
    ((rcrK cf a 1).setWidth 64).msb = cf := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateRight]
  split
  · exact appendCF_hi cf a
  · omega

/-! ## The simulation, per count class -/

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- The model run for group-2 operation `kd` ends in `write_user_rflags`, the GPR write and
`write_iptr`. -/
abbrev ShiftPreX (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpecX kd 8 (s.data.regs.get64 d) c6 f).run σ' = .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx res rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

theorem sar64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPreX 7 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.sar (.reg (.low d .W64)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (sar_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar64_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, rfl, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar64_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result]
  · have h64 : c6.toNat < 64 := c6.isLt
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar64_spec_ge2 _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep af o
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result, sshiftRight_lsb _ _ (by omega : c6.toNat - 1 < 64)]

theorem ror64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPreX 1 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.ror (.reg (.low d .W64)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (ror_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror64_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, rfl, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
  · obtain ⟨hQ, hC⟩ := (ror_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror64_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [hfp, hfa, hfz, hfs, rotateRight_one_pen _ (by decide : 2 ≤ 64)]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror64_spec_ge2 _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (ror_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [hfp, hfa, hfz, hfs]

theorem rcl64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPreX 2 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.rcl (.reg (.low d .W64)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rcl_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl64_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, rfl, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
  · obtain ⟨hQ, hC⟩ := (rcl_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl64_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rclT64, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, take_eq_setWidth, rclT64, rclK_one_msb, rclK]
      rw [bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl64_spec_ge2 _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcl_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rclT64, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT64]

theorem rcr64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPreX 3 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.rcr (.reg (.low d .W64)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rcr_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr64_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, rfl, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
  · obtain ⟨hQ, hC⟩ := (rcr_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr64_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rcrT64, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, take_eq_setWidth, rcrT64, rcrK_one_62]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr64_spec_ge2 _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcr_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rcrT64, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT64]

end Core

end KrakenRefinement.Sim.Shift2
