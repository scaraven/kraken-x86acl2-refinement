import KrakenRefinement.Sim.Forms.AluCarry.Status
import KrakenRefinement.Sim.Lib.AluRR64

/-!
# Batch `AluCarry` (EXTEND-ABC A-1): `adc`/`sbb` on two 64-bit registers

The encoder emits `REX.W 11 /r` / `REX.W 19 /r` (`13`/`1B` under `swap`), as for every ALU
operation (`enc_alu_rr`). The model step goes through the generic `alu_eg_rr_run`/`alu_ge_rr_run`
with the spec runs `gpr_adc_spec_8_run'`/`gpr_sbb_spec_8_run'`; no flag is undefined, so the post
is `sim_gpr_flags_rip`, as for `sub`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluCarry

namespace KrakenRefinement.Sim.AluCarry

/-- `adc r64, r64`. -/
def AdcRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.adc (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-- `sbb r64, r64`. -/
def SbbRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.sbb (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

theorem adcRR64_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.adc (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result
            (dat.regs.get64 r + dat.regs.get64 d + BitVec.ofNat 64 dat.status.cf.toNat) {
            cf := (dat.regs.get64 r + dat.regs.get64 d + BitVec.ofNat 64
                dat.status.cf.toNat).unsigned !=
              (dat.regs.get64 r).unsigned + (dat.regs.get64 d).unsigned + (dat.status.cf.toNat :
                  Int)
            af := ((dat.regs.get64 r + dat.regs.get64 d +
                BitVec.ofNat 64 dat.status.cf.toNat).take 4).unsigned !=
              ((dat.regs.get64 r).take 4).unsigned + ((dat.regs.get64 d).take 4).unsigned +
                (dat.status.cf.toNat : Int),
            of := (dat.regs.get64 r + dat.regs.get64 d + BitVec.ofNat 64
                dat.status.cf.toNat).signed !=
              (dat.regs.get64 r).signed + (dat.regs.get64 d).signed + (dat.status.cf.toNat : Int) }
          regs := dat.regs.set64 d
            (dat.regs.get64 r + dat.regs.get64 d + BitVec.ofNat 64 dat.status.cf.toNat) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem sbbRR64_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.sbb (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    P ⟨{ dat with
          status := .from_result
            (dat.regs.get64 d - dat.regs.get64 r - BitVec.ofNat 64 dat.status.cf.toNat) {
            cf := (dat.regs.get64 d - dat.regs.get64 r - BitVec.ofNat 64
                dat.status.cf.toNat).unsigned !=
              (dat.regs.get64 d).unsigned - (dat.regs.get64 r).unsigned - (dat.status.cf.toNat :
                  Int)
            af := ((dat.regs.get64 d - dat.regs.get64 r -
                BitVec.ofNat 64 dat.status.cf.toNat).take 4).unsigned !=
              ((dat.regs.get64 d).take 4).unsigned - ((dat.regs.get64 r).take 4).unsigned -
                (dat.status.cf.toNat : Int),
            of := (dat.regs.get64 d - dat.regs.get64 r - BitVec.ofNat 64
                dat.status.cf.toNat).signed !=
              (dat.regs.get64 d).signed - (dat.regs.get64 r).signed - (dat.status.cf.toNat : Int) }
          regs := dat.regs.set64 d
            (dat.regs.get64 d - dat.regs.get64 r - BitVec.ofNat 64 dat.status.cf.toNat) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

/-! ## The two proofs -/

/-- One-step simulation (`InstrSimFor Enc.enc`) for `adc r64, r64` (`AdcRR64`). -/
theorem instrSim_adcRR64 : InstrSimFor Enc.enc AdcRR64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_alu_rr (h := hints k) (aw := aw) 2 rfl hbs
  rw [adcRR64_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec := gpr_adc_spec_8_run' A B f
  generalize hV : adcRes A B (cfIn f) = V at hspec
  have hfl : (gprSet σ.regs d V).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d V).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (adcFlags A B (cfIn f) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := gprSet σ.regs d V } := by
    cases hsw : (hints k).swap
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes r d (by simp [hsw])
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      have := alu_eg_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 2 (by decide) (dispatch_11 · · _ _) hf
        (by rw [hd]; exact hA) (by rw [hr]; exact hB) hspec
      rw [this, hd]; rfl
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes d r (by simp [hsw])
      simp only [hsw, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      have := alu_ge_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 2 (dispatch_13 · · _ _) hf
        (by rw [hdg]; exact hA) (by rw [hrm]; exact hB) hspec
      rw [this, hdg]; rfl
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d V).insert .rflags (adcFlags A B (cfIn f) f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 3)
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hfl, adcFlags, rflagsMerge_updFlags]
    exact write_iptr_run (hc 3 (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  subst hV
  rw [adcFlags, cfIn_eq h0] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ (by rw [adc_res_comm]) rfl
    (adc_status64 A B _) rfl rfl (by simp [hsize, ← hpc]) hC.1

/-- One-step simulation (`InstrSimFor Enc.enc`) for `sbb r64, r64` (`SbbRR64`). -/
theorem instrSim_sbbRR64 : InstrSimFor Enc.enc SbbRR64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_alu_rr (h := hints k) (aw := aw) 3 rfl hbs
  rw [sbbRR64_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hlog := hm.log_register_writes
  have hA := hR.regs.1 d
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 d = A at hstep hA
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec := gpr_sbb_spec_8_run' A B f
  generalize hV : sbbRes A B (cfIn f) = V at hspec
  have hfl : (gprSet σ.regs d V).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d V).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (sbbFlags A B (cfIn f) f) 0#32
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 3).setWidth 48)).run
        { σ with regs := gprSet σ.regs d V } := by
    cases hsw : (hints k).swap
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes r d (by simp [hsw])
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      have := alu_eg_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 6 (by decide) (dispatch_19 · · _ _) hf
        (by rw [hd]; exact hA) (by rw [hr]; exact hB) hspec
      rw [this, hd]; rfl
    · obtain ⟨h0, h1, h2⟩ := alu_rr_bytes hbs' hbytes d r (by simp [hsw])
      simp only [hsw, ↓reduceIte] at h1
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      have := alu_ge_rr_run hm hrip hc h0 h1 h2 hr1 hr2 hmod (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 6 (dispatch_1B · · _ _) hf
        (by rw [hdg]; exact hA) (by rw [hrm]; exact hB) hspec
      rw [this, hdg]; rfl
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d V).insert .rflags (sbbFlags A B (cfIn f) f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 3)
        choiceState := σ.choiceState } := by
    rw [hpre, run_bind, write_user_rflags_run _ hfl, sbbFlags, rflagsMerge_updFlags]
    exact write_iptr_run (hc 3 (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog1)
  subst hV
  rw [sbbFlags, cfIn_eq h0] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl
    (sbb_status64 A B _) rfl rfl (by simp [hsize, ← hpc]) hC.1

end KrakenRefinement.Sim.AluCarry
