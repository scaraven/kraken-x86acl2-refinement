import KrakenRefinement.Sim.Forms.Shift2.Kraken32

/-!
# Stage E3 (`S_shift2`): the 32-bit `sar`, `ror`, `rcl`, `rcr`, `shld`, `shrd`, the simulation

Per count class (0, 1, 2..31) the model's spec (`Spec32.lean`, `ShxdSpec.lean`) and Kraken's
successor (`Kraken32.lean`) agree, both writing the zero-extended 32-bit result (also at count 0);
flags Kraken leaves undefined are the model's draws (`sim_wur_gpr`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

/-! ## Bit facts -/

theorem rclK32_one_msb (cf : Bool) (a : BitVec 32) : (rclK32 cf a 1).msb = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_rotateLeft]
  split
  · omega
  · exact appendCF_lo cf a 31 (by decide)

theorem rcrK32_one_30 (cf : Bool) (a : BitVec 32) :
    ((rcrK32 cf a 1).setWidth 32).getLsbD 30 = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateRight]
  split
  · exact appendCF_lo cf a 31 (by decide)
  · omega

theorem shldK32_eq (a b : BitVec 32) (n : Nat) : shldK32 a b n = shldRes32 a b n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [shldK32, shldRes32, BitVec.drop, hi]

theorem shrdK32_eq (a b : BitVec 32) (n : Nat) : shrdK32 a b n = shrdRes32 a b n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [shrdK32, shrdRes32, BitVec.take, hi]

theorem shldRes32_zero (a b : BitVec 32) : shldRes32 a b 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shldRes32, BitVec.shiftLeft_zero, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and]
  rw [BitVec.getLsbD_append]
  simp

theorem shrdRes32_zero (a b : BitVec 32) : shrdRes32 a b 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shrdRes32, BitVec.ushiftRight_zero, BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_append]
  simp [hi]

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (32-bit flags). -/
local macro "wur_simp32" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags32, shxdFlags32, ofMask, afOfMask, afMask,
    Mk_rflagsbits, _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af,
    _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne,
    getLsbD_update_bit_same, getLsbD_bool_to_bits, BitVec.getLsbD_zero,
    show (1#1).getLsbD 0 = true from rfl, Bool.true_eq_false, false_implies, forall_const,
    true_and, and_true] at $h:ident))

/-! ## The simulation, per count class -/

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d r : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- The model run for 32-bit group-2 operation `kd`. -/
abbrev ShiftPre32X (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpecX kd 4 ((s.data.regs.get (.low d .W32)).setWidth 64) c6 f).run σ' =
      .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

/-- The model run for 32-bit `shld` (`l`) or `shrd`. -/
abbrev ShxdPre32 (l : Bool) (s : MachineState) (σ : XState) (d r : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shxdSpec l 4 ((s.data.regs.get (.low d .W32)).setWidth 64)
      ((s.data.regs.get (.low r .W32)).setWidth 64) c6 f).run σ' =
      .ok (res, false, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx ((res.setWidth 32).setWidth 64) rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

theorem sar32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre32X 7 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.sar (.reg (.low d .W32)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (sar32_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar32_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar32_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar32_eff_one k aw d c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [status_from_result32]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (sar32_spec_ge2 _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (sar32_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [status_from_result32, sshiftRight_lsb _ _ (by omega : c6.toNat - 1 < 32)]

theorem ror32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre32X 1 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.ror (.reg (.low d .W32)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (ror32_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror32_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32]
  · obtain ⟨hQ, hC⟩ := (ror32_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror32_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [hfp, hfa, hfz, hfs, rotateRight_one_pen _ (by decide : 2 ≤ 32)]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror32_spec_ge2 _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (ror32_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32]
    · simp only [hfp, hfa, hfz, hfs]

theorem rcl32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre32X 2 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.rcl (.reg (.low d .W32)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rcl32_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl32_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32]
  · obtain ⟨hQ, hC⟩ := (rcl32_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl32_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32, take_eq_setWidth, rclT32, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, take_eq_setWidth, rclT32, rclK32_one_msb, rclK32]
      rw [bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl32_spec_ge2 _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcl32_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32, take_eq_setWidth, rclT32, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT32]

theorem rcr32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShiftPre32X 3 s σ d c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.rcr (.reg (.low d .W32)) c)) s.data).All
      (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (rcr32_eff_zero k aw d c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr32_spec_zero _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32]
  · obtain ⟨hQ, hC⟩ := (rcr32_eff_one k aw d c s.data _ hc6 h1).1 hstep
    obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr32_spec_one _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32, take_eq_setWidth, rcrT32, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, take_eq_setWidth, rcrT32, rcrK32_one_30]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr32_spec_ge2 _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcr32_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32, take_eq_setWidth, rcrT32, hfc]
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT32]

theorem shld32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShxdPre32 true s σ d r c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.shld (.reg (.low d .W32)) (.low r .W32) c))
      s.data).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shld32_eff_zero k aw d r c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shld32_spec_zero _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32, shldRes32_zero]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shld32_spec_one _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shld32_eff_one k aw d r c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32, shldK32_eq]
    · simp only [status_from_result32, shldK32_eq]
      rw [bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shld32_spec_ge2 _ _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shld32_eff_ge2 k aw d r c s.data _ hc6 h2 h32).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32, shldK32_eq]
    · simp only [status_from_result32, shldK32_eq,
        shiftLeft_pred_msb32 _ (by omega : 1 ≤ c6.toNat) h32]

theorem shrd32_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W32 = c6.toNat) (h32 : c6.toNat < 32)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShxdPre32 false s σ d r c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W32 (.shrd (.reg (.low d .W32)) (.low r .W32) c))
      s.data).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shrd32_eff_zero k aw d r c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd32_spec_zero _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    simp only [setWidth_setWidth_32, shrdRes32_zero]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd32_spec_one _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shrd32_eff_one k aw d r c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32, shrdK32_eq]
    · simp only [status_from_result32, shrdK32_eq]
      rw [bne_comm]
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd32_spec_ge2 _ _ c6 h2 h32 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp32 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shrd32_eff_ge2 k aw d r c s.data _ hc6 h2 h32).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [setWidth_setWidth_32, shrdK32_eq]
    · simp only [status_from_result32, shrdK32_eq]

end Core

end KrakenRefinement.Sim.Shift2
