import KrakenRefinement.Sim.Forms.T4.Shxd16K
import KrakenRefinement.Model.Forms.T4.Shxd16
import KrakenRefinement.Sim.Forms.NarrowShift.Sim

/-!
# Stage T4 (round 3): the simulation of `shld`/`shrd` on a 16-bit register

* `shxd16_spec_*`: the model's `shxdSpec l 2` per count class with Kraken's value `shxdV l` and
  CF `shxdCF l` (both `shld` and `shrd`);
* `sim_wur_gpr_cs`: `sim_wur_gpr` for a run that continues from `σ` with another choice state
  (the model's `undef_read` draw above count 16 advances it);
* `shxd16_sim`: per count class the model and Kraken agree. Above 16 Kraken's status and value are
  universally quantified; they are instantiated with the model's six flag draws and the low word
  of its `undef_read` draw, so no count is excluded.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.NarrowShift KrakenRefinement.Model.T4
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Rot816
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowShift KrakenRefinement.Sim.Rmw

namespace KrakenRefinement.Sim.T4

/-! ## Bit facts -/

theorem shxdV16_true (a b : BitVec 16) (n : Nat) :
    shxdV (w := .W16) true a b n = shldRes16 a b n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [shxdV, shldRes16, BitVec.drop, hi]

theorem shxdV16_false (a b : BitVec 16) (n : Nat) :
    shxdV (w := .W16) false a b n = shrdRes16 a b n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [shxdV, shrdRes16, BitVec.take, hi]

theorem shxdV16_zero (l : Bool) (a b : BitVec 16) : shxdV (w := .W16) l a b 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases l
  · rw [shxdV16_false]
    simp only [shrdRes16, BitVec.ushiftRight_zero, BitVec.getLsbD_setWidth]
    rw [BitVec.getLsbD_append]
    simp [hi]
  · rw [shxdV16_true]
    simp only [shldRes16, BitVec.shiftLeft_zero, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp

theorem shxdCF16_true (a : BitVec 16) {n : Nat} (h1 : 1 ≤ n) (h16 : n ≤ 16) :
    shxdCF (w := .W16) true a n = a.getLsbD (16 - n) := by
  simp only [shxdCF, ↓reduceIte]
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  simp only [show 16 - 1 - (n - 1) = 16 - n by omega]
  simp; omega

/-! ## The model's spec per count class, in Kraken's terms -/

section Spec
variable [SailChoice]

theorem shxd16_spec_zero (l : Bool) (x y : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shxdSpec l 2 (x.setWidth 64) (y.setWidth 64) 0#6 f).run σ =
      .ok (x.setWidth 64, false, f, 0#32) σ := by
  cases l
  · simp only [shxdSpec, Bool.false_eq_true, ↓reduceIte]
    rw [shrd16_spec_zero, ← shxdV16_false, shxdV16_zero]
  · simp only [shxdSpec, ↓reduceIte]
    rw [shld16_spec_zero, ← shxdV16_true, shxdV16_zero]

theorem shxd16_spec_one (l : Bool) (x y : BitVec 16) (f : BitVec 32) (σ : XState) :
    (shxdSpec l 2 (x.setWidth 64) (y.setWidth 64) 1#6 f).run σ =
      .ok ((shxdV (w := .W16) l x y 1).setWidth 64, false,
        shxdFlags16 f (shxdCF (w := .W16) l x 1) (x.msb != (shxdV (w := .W16) l x y 1).msb)
          (shxdV (w := .W16) l x y 1), afMask) σ := by
  cases l
  · simp only [shxdSpec, Bool.false_eq_true, ↓reduceIte]
    rw [shrd16_spec_one, shxdV16_false]; rfl
  · simp only [shxdSpec, ↓reduceIte]
    rw [shld16_spec_one, shxdV16_true,
      shxdCF16_true x (Nat.le_refl 1) (by decide)]
    rfl

theorem shxd16_spec_mid (l : Bool) (x y : BitVec 16) (c : BitVec 6) (hc : 2 ≤ c.toNat)
    (hc16 : c.toNat ≤ 16) (f : BitVec 32) (σ : XState) :
    (shxdSpec l 2 (x.setWidth 64) (y.setWidth 64) c f).run σ =
      .ok ((shxdV (w := .W16) l x y c.toNat).setWidth 64, false,
        shiftFlags16 f (shxdCF (w := .W16) l x c.toNat) (shxdV (w := .W16) l x y c.toNat),
        afOfMask) σ := by
  cases l
  · simp only [shxdSpec, Bool.false_eq_true, ↓reduceIte]
    rw [shrd16_spec_mid x y c hc hc16, shxdV16_false]; rfl
  · simp only [shxdSpec, ↓reduceIte]
    rw [shld16_spec_mid x y c hc hc16, shxdV16_true,
      shxdCF16_true x (by omega) hc16]

theorem shxd16_spec_big (l : Bool) (x y : BitVec 16) (c : BitVec 6) (hc : 16 < c.toNat)
    (f : BitVec 32) :
    ∃ res : BitVec 64, ∀ σ : XState, (shxdSpec l 2 (x.setWidth 64) (y.setWidth 64) c f).run σ =
      .ok (res, true, f, bigMask16 f) σ := by
  cases l
  · exact ⟨_, fun σ => shrd16_spec_big x y c hc f σ⟩
  · exact ⟨_, fun σ => shld16_spec_big x y c hc f σ⟩

end Spec

/-! ## The simulation -/

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- `sim_wur_gpr` for a model run that continues from `σ` with choice state `cs0`. -/
theorem sim_wur_gpr_cs (hR : R E hints s σ) (d : Reg64) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) {out undef : BitVec 32} {res : BitVec 64} {rex : BitVec 8}
    {idx : BitVec 4} (hidx : regOfIdx idx = d) {pc : BitVec 64} (hpcc : Canonical pc)
    (cs0 : SailChoice.src.α)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx res rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run { σ with choiceState := cs0 })
    (hK : ∀ c p a z sf o : Bool, WurBits out undef c p a z sf o →
      ∃ s', Q s' ∧ s'.data.regs = s.data.regs.set64 d res ∧ s'.data.zmms = s.data.zmms ∧
        s'.data.status = ⟨c, p, a, z, sf, o⟩ ∧ s'.data.df = s.data.df ∧
        s'.data.dmem = s.data.dmem ∧ pc = s'.pc.toBitVec ∧ Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨c, p, a, z, sf, o, cs, hc, hp, ha, hz, hs, ho, hw⟩ :=
    write_user_rflags_ex (σ := { σ with choiceState := cs0 }) out undef hf
  have hb : WurBits out undef (c.getLsbD 0) (p.getLsbD 0) (a.getLsbD 0) (z.getLsbD 0)
      (sf.getLsbD 0) (o.getLsbD 0) := by
    simp only [WurBits, bool_to_bits_getLsbD]
    exact ⟨hc, hp, ha, hz, hs, ho⟩
  obtain ⟨s', hQ, hregs, hzm, hst, hdf, hdm, hpc, hcan⟩ := hK _ _ _ _ _ _ hb
  have hlog := hR.mode.log_register_writes
  have hlog1 : (σ.regs.insert .rflags (updFlags f c p a z sf o)).get? .log_register_writes =
      some false := by rw [get?_insert_ne (by decide)]; exact hlog
  have hrun' : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d res).insert .rflags (updFlags f (bool_to_bits (c.getLsbD 0))
          (bool_to_bits (p.getLsbD 0)) (bool_to_bits (a.getLsbD 0)) (bool_to_bits (z.getLsbD 0))
          (bool_to_bits (sf.getLsbD 0)) (bool_to_bits (o.getLsbD 0)))).insert .rip pc
        choiceState := cs } := by
    rw [hrun, run_bind, hw]
    dsimp only
    rw [run_bind, write_rgfi_size8_run
      (σ := { σ with regs := σ.regs.insert .rflags (updFlags f c p a z sf o), choiceState := cs })
      _ _ _ hlog1]
    dsimp only
    rw [write_iptr_run hpcc
      (by rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog1)]
    simp only [bool_to_bits_getLsbD, hidx, gprSet_insert_rflags]
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun' hQ hregs hzm hst hdf hdm hpc hcan

end Post

/-- Bits of the model's `out`/`undef` values in a `WurBits` hypothesis (16-bit `shld`/`shrd`). -/
local macro "wur_simp16" " at " h:ident : tactic => `(tactic| (
  rw [wurBits_iff] at $h:ident
  simp (disch := decide) only [shiftFlags16, shxdFlags16, ofMask, afOfMask, afMask,
    Mk_rflagsbits, _update_rflagsbits_cf, _update_rflagsbits_pf, _update_rflagsbits_af,
    _update_rflagsbits_zf, _update_rflagsbits_sf, _update_rflagsbits_of, getLsbD_update_bit_ne,
    getLsbD_update_bit_same, getLsbD_bool_to_bits, BitVec.getLsbD_zero,
    show (1#1).getLsbD 0 = true from rfl, Bool.true_eq_false, false_implies, forall_const,
    true_and, and_true] at $h:ident))

section Core
variable [Host] [SailChoice] {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
  {s : MachineState} {σ : XState} {Q : MachineState → Prop} {d r : Reg64} {c : ShiftCountExpr}
  {c6 : BitVec 6} {f : BitVec 32} {idx : BitVec 4} {rex : BitVec 8} {pc : BitVec 64}

/-- The model run of 16-bit `shld` (`l`) or `shrd` on register `d` with source `r`: for every
spec result, the flag write and the low word of some `v` merged into `d` from some choice state,
with `v` the spec's result and the choice state unchanged when the result is defined. -/
abbrev ShxdPre16 (l : Bool) (s : MachineState) (σ : XState) (d r : Reg64) (c6 : BitVec 6)
    (f : BitVec 32) (idx : BitVec 4) (rex : BitVec 8) (pc : BitVec 64) : Prop :=
  ∀ {res : BitVec 64} {u : Bool} {out undef : BitVec 32},
    (∀ σ', (shxdSpec l 2 ((s.data.regs.get (.low d .W16)).setWidth 64)
      ((s.data.regs.get (.low r .W16)).setWidth 64) c6 f).run σ' =
      .ok (res, u, out, undef) σ') →
    ∃ (cs0 : SailChoice.src.α) (v : BitVec 64), (u = false → v = res ∧ cs0 = σ.choiceState) ∧
    (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags out undef
          write_rgfi_size (bits_of_int 8 4) idx (mergeLow16 (s.data.regs.get64 d) (v.setWidth 16))
            rex
          write_iptr .Mode_64bit (pc.setWidth 48)).run { σ with choiceState := cs0 }

theorem shxd16_sim (l : Bool) (hR : R Enc.enc hints s σ) (hf : σ.regs.get? .rflags = some f)
    (hc6 : c.interpMasked s.data ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      .W16 = c6.toNat)
    (hidx : regOfIdx idx = d) (hpcc : Canonical pc)
    (hpcK : pc = (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec)
    (hpre : ShxdPre16 l s σ d r c6 f idx rex pc)
    (hstep : (instrEffect k (.regular aw .W16 (shxdOperation l (.reg (.low d .W16)) (.low r .W16)
      c)) s.data).All (fun s' => Q s' ∧ CanonSucc s')) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨hfc, hfp, hfa, hfz, hfs, hfo⟩ := flagsAgree_bits hR.flags hf
  rcases (by omega : c6.toNat = 0 ∨ c6.toNat = 1 ∨ (2 ≤ c6.toNat ∧ c6.toNat ≤ 16) ∨
    16 < c6.toNat) with h0 | h1 | ⟨h2, hw⟩ | hw
  · obtain ⟨hQ, hC⟩ := (shxd16_eff_zero k aw l d r c s.data _ hc6 h0).1 hstep
    obtain rfl : c6 = 0#6 := BitVec.eq_of_toNat_eq h0
    obtain ⟨cs0, v, hv, hrun⟩ := hpre (shxd16_spec_zero l _ _ f)
    obtain ⟨rfl, -⟩ := hv rfl
    refine sim_wur_gpr_cs hR d hf hidx hpcc cs0 hrun ?_
    intro cf pf af zf sf o hW
    wur_simp16 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨_, hQ, ?_, rfl, by rw [hfc, hfp, hfa, hfz, hfs, hfo], rfl, rfl, hpcK, hC.1⟩
    rw [mergeLow16_setWidth]
  · obtain rfl : c6 = 1#6 := BitVec.eq_of_toNat_eq h1
    obtain ⟨cs0, v, hv, hrun⟩ := hpre (shxd16_spec_one l _ _ f)
    obtain ⟨rfl, -⟩ := hv rfl
    refine sim_wur_gpr_cs hR d hf hidx hpcc cs0 hrun ?_
    intro cf pf af zf sf o hW
    wur_simp16 at hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shxd16_eff_one k aw l d r c s.data _ hc6 h1).1 hstep af
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16]
      rw [bne_comm]
  · obtain ⟨cs0, v, hv, hrun⟩ := hpre (shxd16_spec_mid l _ _ c6 h2 hw f)
    obtain ⟨rfl, -⟩ := hv rfl
    refine sim_wur_gpr_cs hR d hf hidx hpcc cs0 hrun ?_
    intro cf pf af zf sf o hW
    wur_simp16 at hW
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
    obtain ⟨hQ, hC⟩ := (shxd16_eff_mid k aw l d r c s.data _ hc6 h2 hw).1 hstep af o
    refine ⟨_, hQ, ?_, rfl, ?_, rfl, rfl, hpcK, hC.1⟩
    · rw [mergeLow16_setWidth]
    · simp only [status_from_result16]
  · obtain ⟨res, hs⟩ := shxd16_spec_big l (s.data.regs.get (.low d .W16))
      (s.data.regs.get (.low r .W16)) c6 hw f
    obtain ⟨cs0, v, -, hrun⟩ := hpre hs
    refine sim_wur_gpr_cs hR d hf hidx hpcc cs0 hrun ?_
    intro cf pf af zf sf o _
    obtain ⟨hQ, hC⟩ := (shxd16_eff_big k aw l d r c s.data _ hc6 hw).1 hstep
      ⟨cf, pf, af, zf, sf, o⟩ (v.setWidth 16)
    exact ⟨_, hQ, by rw [mergeLow16_eq], rfl, rfl, rfl, rfl, hpcK, hC.1⟩

end Core

end KrakenRefinement.Sim.T4
