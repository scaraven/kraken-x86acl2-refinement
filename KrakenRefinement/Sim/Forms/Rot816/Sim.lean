import KrakenRefinement.Sim.Forms.Rot816.Start

/-!
# Stage E7 (`S_rot816`): the 8- and 16-bit `rol`, `ror`, `rcl`, `rcr`, the simulation

Per count class (0, 1, 2 up to the rotation width) the model's spec (`Model/Forms/Rot816/Spec.lean`)
and Kraken's successor (`Kraken.lean`) agree; both replace the low 8 or 16 bits of the register and
keep the rest (`mergeLow8_setWidth`, `mergeLow16_setWidth`). OF for counts other than 1 is the
model's draw (`sim_wur_gpr`). Each simulation takes the count bound `hb` (at most 8, 16, 9 or 17):
the model's rotation was exact only up to it before the I-6 translator fix of round 4 stage P4;
`SimAll.lean` proves the same cells without the bound.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2

namespace KrakenRefinement.Sim.Rot816

/-! ## Bit facts -/

theorem rotateLeft_one_lsbN {w : Nat} (hw : 2 ≤ w) (a : BitVec w) :
    (a.rotateLeft 1).getLsbD 0 = a.msb := by
  rw [BitVec.getLsbD_rotateLeft, BitVec.msb_eq_getLsbD_last]
  simp only [Nat.mod_eq_of_lt (show 1 < w by omega)]
  split <;> first | omega | (congr 1 <;> omega) | (congr 1)

theorem rclK_one_msbN {w : Nat} (hw : 2 ≤ w) (cf : Bool) (a : BitVec w) :
    ((BitVec.ofBool cf ++ a).rotateLeft 1).msb = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_rotateLeft]
  simp only [Nat.mod_eq_of_lt (show 1 < 1 + w by omega)]
  split
  · omega
  · simp only [show 1 + w - 1 - 1 = w - 1 by omega, show 1 + w - 1 < 1 + w by omega,
      decide_true, Bool.true_and]
    exact appendCF_lo cf a (w - 1) (by omega)

theorem rcrK_one_penN {w : Nat} (hw : 2 ≤ w) (cf : Bool) (a : BitVec w) :
    (((BitVec.ofBool cf ++ a).rotateRight 1).setWidth w).getLsbD (w - 2) = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateRight]
  simp only [Nat.mod_eq_of_lt (show 1 < 1 + w by omega)]
  split
  · simp only [show w - 2 < w by omega, decide_true, Bool.true_and,
    show 1 + (w - 2) = w - 1 by omega]
    exact appendCF_lo cf a (w - 1) (by omega)
  · omega

theorem mergeLow16_eq (old : BitVec 64) (b : BitVec 16) : mergeLow16 old b = old.replaceLow b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold BitVec.replaceLow BitVec.drop
  rw [BitVec.getLsbD_setWidth, show (BitVec.extractLsb' 16 (64 - 16) old).append b =
    BitVec.extractLsb' 16 (64 - 16) old ++ b from rfl, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  simp only [mergeLow16, changeSlice_bits, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  have e15 : (((0 : Nat) : Int) + ((16 : Nat) : Int) - 1).toNat = 15 := by decide
  rw [e15]
  by_cases h16 : i < 16
  · simp [h16, hi]
  · simp [h16, show 16 + (i - 16) = i by omega,
      show i - 16 < 64 - 16 by omega]

theorem mergeLow16_setWidth (A : BitVec 64) (x : BitVec 16) :
    mergeLow16 A ((x.setWidth 64).setWidth 16) = A.replaceLow x := by
  rw [show (x.setWidth 64).setWidth 16 = x by apply BitVec.eq_of_toNat_eq; simp, mergeLow16_eq]

theorem mergeLow8_setWidth' (A : BitVec 64) (x : BitVec 8) :
    mergeLow8 A ((x.setWidth 64).setWidth 8) = A.replaceLow x := mergeLow8_setWidth A x

theorem mergeLow16_setWidth' (A : BitVec 64) (x : BitVec 16) :
    mergeLow16 A ((x.setWidth 64).setWidth 16) = A.replaceLow x := mergeLow16_setWidth A x

theorem get_low16 (m : Reg64s) (r : Reg64) : m.get (.low r .W16) = (m.get64 r).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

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

/-- The model run for 8-bit group-2 operation `kd`. -/
abbrev ShiftPre8X (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpecX kd 1 ((s.data.regs.get (.low d .W8)).setWidth 64) c6 f).run σ' =
      .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx
            (mergeLow8 (s.data.regs.get64 d) (res.setWidth 8)) rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

theorem rol8_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat) (hb : c6.toNat ≤ 8)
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
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol8_spec_ge2 _ c6 h2 hb f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rol8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [hfp, hfa, hfz, hfs]

theorem ror8_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat) (hb : c6.toNat ≤ 8)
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
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror8_spec_ge2 _ c6 h2 hb f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (ror8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow8_setWidth]
    · simp only [hfp, hfa, hfz, hfs]

theorem rcl8_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat) (hb : c6.toNat ≤ 9)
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
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl8_spec_ge2 _ c6 h2 hb f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcl8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rclT8, hfc, mergeLow8_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT8]

theorem rcr8_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W8 = c6.toNat) (hb : c6.toNat ≤ 9)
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
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr8_spec_ge2 _ c6 h2 hb f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcr8_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rcrT8, hfc, mergeLow8_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT8]


/-- The model run for 16-bit group-2 operation `kd`. -/
abbrev ShiftPre16X (kd : Nat) (s : MachineState) (σ : XState) (d : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shiftSpecX kd 2 ((s.data.regs.get (.low d .W16)).setWidth 64) c6 f).run σ' =
      .ok (res, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx
            (mergeLow16 (s.data.regs.get64 d) (res.setWidth 16)) rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

theorem rol16_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat) (hb : c6.toNat ≤ 16)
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
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rol16_spec_ge2 _ c6 h2 hb f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rol16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [hfp, hfa, hfz, hfs]

theorem ror16_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat) (hb : c6.toNat ≤ 16)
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
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (ror16_spec_ge2 _ c6 h2 hb f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (ror16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [hfp, hfa, hfz, hfs]

theorem rcl16_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat) (hb : c6.toNat ≤ 17)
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
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcl16_spec_ge2 _ c6 h2 hb f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcl16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rclT16, hfc, mergeLow16_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, rclT16]

theorem rcr16_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat) (hb : c6.toNat ≤ 17)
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
  · refine sim_wur_gpr hR d hf hidx hpcc (hpre (rcr16_spec_ge2 _ c6 h2 hb f)) ?_
    intro cf pf af zf sf o hW
    wur_simp816 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (rcr16_eff_ge2 k aw d c s.data _ hc6 h2).1 hstep o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · simp only [take_eq_setWidth, rcrT16, hfc, mergeLow16_setWidth']
    · simp only [hfc, hfp, hfa, hfz, hfs, rcrT16]


end Core

end KrakenRefinement.Sim.Rot816
