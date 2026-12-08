import KrakenRefinement.Sim.Forms.Shift2.Sim64

/-!
# Stage E3 (`S_shift2`): `shld r64, r64, imm8|cl` and `shrd r64, r64, imm8`

Encoded `REX.W 0F A4|A5|AC /r [ib]` (`enc_shxd64_*`), the source in ModRM `reg`. Both sides mask
the count to 6 bits, so it is below 64 and the result is defined. Kraken's `shld` value is
`shldK` below (the high half of `(a ++ b) <<< n`), equal to the model's `shldRes`
(`shldK_eq`); `shrd`'s is `shrdRes` (stage C2). AF (and OF from count 2) are Kraken's universal
choices and the model's draws (`sim_wur_gpr`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

/-- `shld r64, r64, imm8`. -/
def ShldI64 (i : Instr) : Prop :=
  ∃ aw d r e, i = .regular aw .W64 (.shld (.reg (.low d .W64)) (.low r .W64) (.imm8 e))

/-- `shld r64, r64, cl`. -/
def ShldCL64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.shld (.reg (.low d .W64)) (.low r .W64) .cl)

/-- `shrd r64, r64, imm8`. -/
def ShrdI64 (i : Instr) : Prop :=
  ∃ aw d r e, i = .regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) (.imm8 e))

/-- Kraken's `shld` value at 64 bits. -/
abbrev shldK (a b : BitVec 64) (n : Nat) : BitVec 64 := ((((a ++ b) <<< n).drop 64).setWidth 64)

theorem shldK_eq (a b : BitVec 64) (n : Nat) : shldK a b n = shldRes a b n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [shldK, shldRes, BitVec.drop, hi]

theorem shldRes_zero (a b : BitVec 64) : shldRes a b 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shldRes, BitVec.shiftLeft_zero, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and]
  rw [BitVec.getLsbD_append]
  simp

theorem shrdRes_zero (a b : BitVec 64) : shrdRes a b 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shrdRes, BitVec.ushiftRight_zero, BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_append]
  simp [hi]

/-! ## Kraken's effect, per count class

`shrdX_eff_zero`, `shrdX_eff_one` and `shrdX_eff_ge2` generalise stage C2's `shrd_eff_zero`,
`shrd_eff_one` and `shrd_eff_ge2` (`Sim/Forms/AluImm/Shrd64.lean`) from the count `.cl` to any
count expression `c`, so the imm8 form uses them too. C2's lemmas are not edited (§2.4). -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d r : Reg64) (c : ShiftCountExpr) (dat : MachineData)
  (P : MachineState → Prop) {n : Nat}
  (hn : c.interpMasked dat ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
    .W64 = n)

/-- The common unfolding of the `shld`/`shrd` effects. -/
local macro "shxd_eff" : tactic => `(tactic| (
  simp only [← get_low64]
  set_option maxRecDepth 20000 in
  simp only [instrEffect, Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp,
    MachineData.set, apply_ite (Effects.All _), Effects.All]))

include hn in
theorem shld_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.shld (.reg (.low d .W64)) (.low r .W64) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shxd_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shld_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.shld (.reg (.low d .W64)) (.low r .W64) c)) dat).All P ↔
    ∀ af : Bool, P (succK k d dat (.from_result (shldK (dat.regs.get64 d) (dat.regs.get64 r) 1)
      { cf := (dat.regs.get64 d).msb, af,
        of := (shldK (dat.regs.get64 d) (dat.regs.get64 r) 1).msb != (dat.regs.get64 d).msb })
      (shldK (dat.regs.get64 d) (dat.regs.get64 r) 1)) := by
  subst h1
  shxd_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show ¬ (1 > Width.W64.bits) by decide, Nat.sub_self, BitVec.shiftLeft_zero]
  exact Iff.rfl

include hn in
theorem shld_eff_ge2 (h2 : 2 ≤ n) (h64 : n < 64) :
    (instrEffect k (.regular aw .W64 (.shld (.reg (.low d .W64)) (.low r .W64) c)) dat).All P ↔
    ∀ af o : Bool, P (succK k d dat
      (.from_result (shldK (dat.regs.get64 d) (dat.regs.get64 r) n)
        { cf := ((dat.regs.get64 d) <<< (n - 1)).msb, af, of := o })
      (shldK (dat.regs.get64 d) (dat.regs.get64 r) n)) := by
  shxd_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show ¬ (n > Width.W64.bits) from Nat.not_lt.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le h64
      (Nat.le_refl _))), Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shrdX_eff_zero (h0 : n = 0) :
    (instrEffect k (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) c)) dat).All P ↔
    P (succK k d dat dat.status (dat.regs.get64 d)) := by
  subst h0
  shxd_eff
  simp only [hn, beq_self_eq_true, ↓reduceIte]
  exact Iff.rfl

include hn in
theorem shrdX_eff_one (h1 : n = 1) :
    (instrEffect k (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) c)) dat).All P ↔
    ∀ af : Bool, P (succK k d dat (.from_result (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) 1)
      { cf := (dat.regs.get64 d).getLsbD 0, af,
        of := (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) 1).msb != (dat.regs.get64 d).msb })
      (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) 1)) := by
  subst h1
  shxd_eff
  simp only [hn, show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, show ¬ (1 > Width.W64.bits) by decide, Nat.sub_self]
  exact Iff.rfl

include hn in
theorem shrdX_eff_ge2 (h2 : 2 ≤ n) (h64 : n < 64) :
    (instrEffect k (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) c)) dat).All P ↔
    ∀ af o : Bool, P (succK k d dat
      (.from_result (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) n)
        { cf := (dat.regs.get64 d).getLsbD (n - 1), af, of := o })
      (shrdRes (dat.regs.get64 d) (dat.regs.get64 r) n)) := by
  shxd_eff
  simp only [hn, show (n == 0) = false by simp; omega, show (n == 1) = false by simp; omega,
    show ¬ (n > Width.W64.bits) from Nat.not_lt.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le h64
      (Nat.le_refl _))), Bool.false_eq_true, ↓reduceIte]
  exact Iff.rfl

end Kraken

/-- `wur_simp` with `shld`/`shrd`'s count-1 flags. -/
local macro "wur_simp_shxd" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shrdFlags1, shiftFlags, ofMask, afOfMask, afMask, Mk_rflagsbits,
    _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af, _update_rflagsbits_zf,
    _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne, getLsbD_update_bit_same,
    getLsbD_bool_to_bits, BitVec.getLsbD_zero, show (1#1).getLsbD 0 = true from rfl,
    Bool.true_eq_false, false_implies, forall_const, true_and, and_true] at $h:ident))

/-! ## The simulation, per count class -/

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d r : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- The model run for `shld` (`l`) or `shrd` at 64 bits. -/
abbrev ShxdPre (l : Bool) (s : MachineState) (σ : XState) (d r : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {out undef : BitVec 32},
    (∀ σ', (shxdSpec l 8 (s.data.regs.get64 d) (s.data.regs.get64 r) c6 f).run σ' =
      .ok (res, false, out, undef) σ') →
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx res rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run σ

theorem shld64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShxdPre true s σ d r c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.shld (.reg (.low d .W64)) (.low r .W64) c))
      s.data).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shld_eff_zero k aw d r c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shld64_spec_zero _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, by rw [shldRes_zero], rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK,
      hC.1⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shld64_spec_one _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shld_eff_one k aw d r c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, by rw [shldK_eq], rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result, shldK_eq]
    rw [bne_comm]
  · have h64 : c6.toNat < 64 := c6.isLt
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shld64_spec_ge2 _ _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shld_eff_ge2 k aw d r c s.data _ hc6 h2 h64).1 hstep af o
    refine ⟨_, hQ, by rw [shldK_eq], rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result, shldK_eq, shiftLeft_pred_msb _ (by omega : 1 ≤ c6.toNat) h64]

theorem shrdX64_sim (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W64 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShxdPre false s σ d r c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W64 (.shrd (.reg (.low d .W64)) (.low r .W64) c))
      s.data).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ 2 ≤ c6.toNat) with h0 | h1 | h2
  · obtain ⟨hQ, hC⟩ := (shrdX_eff_zero k aw d r c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd64_spec_zero _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    exact ⟨_, hQ, by rw [shrdRes_zero], rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK,
      hC.1⟩
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd64_spec_one _ _ f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shrdX_eff_one k aw d r c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result]
    rw [bne_comm]
  · have h64 : c6.toNat < 64 := c6.isLt
    refine sim_wur_gpr hR d hf hidx hpcc (hpre (shrd64_spec_ge2 _ _ c6 h2 f)) ?_
    intro cf pf af zf sf o hW
    wur_simp_shxd at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shrdX_eff_ge2 k aw d r c s.data _ hc6 h2 h64).1 hstep af o
    refine ⟨_, hQ, rfl, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    simp only [status_from_result]

end Core

/-! ## The three forms -/

theorem instrSim_shldI64 : InstrSimFor Enc.enc ShldI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd64_imm_start true (k := k) (aw := aw) (d := d)
    (r := r) (e := e) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) hf
  exact shld64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shldCL64 : InstrSimFor Enc.enc ShldCL64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd64_cl_start true (k := k) (aw := aw) (d := d)
    (r := r) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) (hR.regs.1 .rcx) hf
  exact shld64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shrdI64 : InstrSimFor Enc.enc ShrdI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd64_imm_start false (k := k) (aw := aw) (d := d)
    (r := r) (e := e) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) hf
  exact shrdX64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

end KrakenRefinement.Sim.Shift2
