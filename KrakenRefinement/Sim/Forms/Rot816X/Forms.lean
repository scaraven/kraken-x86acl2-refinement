import KrakenRefinement.Sim.Forms.Rot816.SimAll
import KrakenRefinement.Sim.Forms.NarrowShift.Start

/-!
# Stage P4 (round 4, `S_rot816X`): the forms

`rol`, `ror`, `rcl`, `rcr` of a low byte register (`al`..`dil`, `r8b`..`r15b`) or a 16-bit
register by an immediate count (any count expression, any value) or by `cl`. Encodings
`[REX] D0/C0/D2 /k [ib]` and `66 [REX] D1/C1/D3 /k [ib]`. Stage E7's `S_rot816` admitted only a
literal count whose masked value is at most the rotation width, because the model's rotation was
wrong above it (issue I-6); the I-6 translator fix (REGEN-2026-NOTES item 20) removed the defect,
and the simulations `*_sim_all` (`Sim/Forms/Rot816/SimAll.lean`) cover every count. The
hardware sweep `test/hw/r4-P4/rot/` checks the model, Kraken and the CPU at every masked count.
The high-byte registers `ah`..`bh` are not admitted (the decode lemmas cover low-byte registers
only).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Rot816
open KrakenRefinement.Sim.NarrowShift

namespace KrakenRefinement.Sim.Rot816X

/-- `rol r8, imm8`, any count. -/
def RolI8X (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.rol (.reg (.low d .W8)) (.imm8 e))

/-- `rol r8, cl`. -/
def RolCL8 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W8 (.rol (.reg (.low d .W8)) .cl)

/-- `ror r8, imm8`, any count. -/
def RorI8X (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.ror (.reg (.low d .W8)) (.imm8 e))

/-- `ror r8, cl`. -/
def RorCL8 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W8 (.ror (.reg (.low d .W8)) .cl)

/-- `rcl r8, imm8`, any count. -/
def RclI8X (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.rcl (.reg (.low d .W8)) (.imm8 e))

/-- `rcl r8, cl`. -/
def RclCL8 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W8 (.rcl (.reg (.low d .W8)) .cl)

/-- `rcr r8, imm8`, any count. -/
def RcrI8X (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.rcr (.reg (.low d .W8)) (.imm8 e))

/-- `rcr r8, cl`. -/
def RcrCL8 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W8 (.rcr (.reg (.low d .W8)) .cl)

/-- `rol r16, imm8`, any count. -/
def RolI16X (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W16 (.rol (.reg (.low d .W16)) (.imm8 e))

/-- `rol r16, cl`. -/
def RolCL16 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W16 (.rol (.reg (.low d .W16)) .cl)

/-- `ror r16, imm8`, any count. -/
def RorI16X (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W16 (.ror (.reg (.low d .W16)) (.imm8 e))

/-- `ror r16, cl`. -/
def RorCL16 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W16 (.ror (.reg (.low d .W16)) .cl)

/-- `rcl r16, imm8`, any count. -/
def RclI16X (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W16 (.rcl (.reg (.low d .W16)) (.imm8 e))

/-- `rcl r16, cl`. -/
def RclCL16 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W16 (.rcl (.reg (.low d .W16)) .cl)

/-- `rcr r16, imm8`, any count. -/
def RcrI16X (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W16 (.rcr (.reg (.low d .W16)) (.imm8 e))

/-- `rcr r16, cl`. -/
def RcrCL16 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W16 (.rcr (.reg (.low d .W16)) .cl)

theorem instrSim_rolI8X : InstrSimFor Enc.enc RolI8X := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := e) 0
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  exact rol8_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rolCL8 : InstrSimFor Enc.enc RolCL8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_cl_start (aw := aw) (d := d) 0
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low8] at hpre
  exact rol8_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rorI8X : InstrSimFor Enc.enc RorI8X := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := e) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  exact ror8_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rorCL8 : InstrSimFor Enc.enc RorCL8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_cl_start (aw := aw) (d := d) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low8] at hpre
  exact ror8_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rclI8X : InstrSimFor Enc.enc RclI8X := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := e) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  exact rcl8_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rclCL8 : InstrSimFor Enc.enc RclCL8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_cl_start (aw := aw) (d := d) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low8] at hpre
  exact rcl8_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rcrI8X : InstrSimFor Enc.enc RcrI8X := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := e) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  exact rcr8_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rcrCL8 : InstrSimFor Enc.enc RcrCL8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_cl_start (aw := aw) (d := d) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low8] at hpre
  exact rcr8_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rolI16X : InstrSimFor Enc.enc RolI16X := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := e) 0
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  exact rol16_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rolCL16 : InstrSimFor Enc.enc RolCL16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift16_cl_start (aw := aw) (d := d) 0
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low16] at hpre
  exact rol16_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rorI16X : InstrSimFor Enc.enc RorI16X := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := e) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  exact ror16_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rorCL16 : InstrSimFor Enc.enc RorCL16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift16_cl_start (aw := aw) (d := d) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low16] at hpre
  exact ror16_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rclI16X : InstrSimFor Enc.enc RclI16X := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := e) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  exact rcl16_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rclCL16 : InstrSimFor Enc.enc RclCL16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift16_cl_start (aw := aw) (d := d) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low16] at hpre
  exact rcl16_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rcrI16X : InstrSimFor Enc.enc RcrI16X := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := e) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  exact rcr16_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rcrCL16 : InstrSimFor Enc.enc RcrCL16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift16_cl_start (aw := aw) (d := d) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low16] at hpre
  exact rcr16_sim_all hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

end KrakenRefinement.Sim.Rot816X
