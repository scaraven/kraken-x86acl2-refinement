import KrakenRefinement.Sim.Forms.Shift2.Sim64

/-!
# Stage E3 (`S_shift2`): the group-2 forms on a 64-bit register

`sar`, `ror`, `rcl`, `rcr r64, imm8|cl` and `rol r64, cl`: any register, any count expression,
encoded `REX.W D1/C1/D3 /k`. Each `InstrSimFor` proof is the fetch, the start lemma
(`grp2_64_imm_start`, `grp2_64_cl_start`) and the per-count simulation (`Sim64.lean`; `rol64_sim`
of stage C2 for `rol`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

/-- `sar r64, imm8`. -/
def SarI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.sar (.reg (.low d .W64)) (.imm8 e))

/-- `sar r64, cl`. -/
def SarCL64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.sar (.reg (.low d .W64)) .cl)

/-- `ror r64, imm8`. -/
def RorI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.ror (.reg (.low d .W64)) (.imm8 e))

/-- `ror r64, cl`. -/
def RorCL64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.ror (.reg (.low d .W64)) .cl)

/-- `rcl r64, imm8`. -/
def RclI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.rcl (.reg (.low d .W64)) (.imm8 e))

/-- `rcl r64, cl`. -/
def RclCL64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.rcl (.reg (.low d .W64)) .cl)

/-- `rcr r64, imm8`. -/
def RcrI64 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W64 (.rcr (.reg (.low d .W64)) (.imm8 e))

/-- `rcr r64, cl`. -/
def RcrCL64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.rcr (.reg (.low d .W64)) .cl)

/-- `rol r64, cl`. -/
def RolCL64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.rol (.reg (.low d .W64)) .cl)

theorem instrSim_sarI64 : InstrSimFor Enc.enc SarI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_imm_start (aw := aw) (d := d) (e := e) 7
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  exact sar64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_sarCL64 : InstrSimFor Enc.enc SarCL64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_cl_start (k := k) (aw := aw) (d := d) 7
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  exact sar64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_rorI64 : InstrSimFor Enc.enc RorI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_imm_start (aw := aw) (d := d) (e := e) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  exact ror64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_rorCL64 : InstrSimFor Enc.enc RorCL64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_cl_start (k := k) (aw := aw) (d := d) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  exact ror64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_rclI64 : InstrSimFor Enc.enc RclI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_imm_start (aw := aw) (d := d) (e := e) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  exact rcl64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_rclCL64 : InstrSimFor Enc.enc RclCL64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_cl_start (k := k) (aw := aw) (d := d) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  exact rcl64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_rcrI64 : InstrSimFor Enc.enc RcrI64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_imm_start (aw := aw) (d := d) (e := e) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  exact rcr64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_rcrCL64 : InstrSimFor Enc.enc RcrCL64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_cl_start (k := k) (aw := aw) (d := d) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  exact rcr64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_rolCL64 : InstrSimFor Enc.enc RolCL64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_64_cl_start (k := k) (aw := aw) (d := d) 0
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  rw [shiftSpecX_eq 0 (Or.inl rfl)] at hpre
  exact rol64_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

end KrakenRefinement.Sim.Shift2
