import KrakenRefinement.Sim.Forms.Shift2.Sim32

/-!
# Stage E3 (`S_shift2`): the 32-bit forms

`sar`, `ror`, `rcl`, `rcr r32, imm8|cl`, `rol`/`shl`/`shr r32, cl`, `shld r32, r32, imm8|cl` and
`shrd r32, r32, imm8|cl`: any registers, any count expression; encodings `[REX] D1/C1/D3 /k`
and `[REX] 0F A4|A5|AC|AD /r [ib]` (no REX.W). Each `InstrSimFor` proof is the fetch, the start
lemma (`Start.lean`) and the per-count simulation (`Sim32.lean`; `rol32_sim`, `shl32_sim`,
`shr32_sim` of stage C2 for `rol`, `shl`, `shr`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

/-- `sar r32, imm8`. -/
def SarI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.sar (.reg (.low d .W32)) (.imm8 e))

/-- `sar r32, cl`. -/
def SarCL32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.sar (.reg (.low d .W32)) .cl)

/-- `ror r32, imm8`. -/
def RorI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.ror (.reg (.low d .W32)) (.imm8 e))

/-- `ror r32, cl`. -/
def RorCL32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.ror (.reg (.low d .W32)) .cl)

/-- `rcl r32, imm8`. -/
def RclI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.rcl (.reg (.low d .W32)) (.imm8 e))

/-- `rcl r32, cl`. -/
def RclCL32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.rcl (.reg (.low d .W32)) .cl)

/-- `rcr r32, imm8`. -/
def RcrI32 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W32 (.rcr (.reg (.low d .W32)) (.imm8 e))

/-- `rcr r32, cl`. -/
def RcrCL32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.rcr (.reg (.low d .W32)) .cl)

/-- `rol r32, cl`. -/
def RolCL32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.rol (.reg (.low d .W32)) .cl)

/-- `shl r32, cl`. -/
def ShlCL32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.shl (.reg (.low d .W32)) .cl)

/-- `shr r32, cl`. -/
def ShrCL32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.shr (.reg (.low d .W32)) .cl)

/-- `shld r32, r32, imm8`. -/
def ShldI32 (i : Instr) : Prop :=
  ∃ aw d r e, i = .regular aw .W32 (.shld (.reg (.low d .W32)) (.low r .W32) (.imm8 e))

/-- `shld r32, r32, cl`. -/
def ShldCL32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.shld (.reg (.low d .W32)) (.low r .W32) .cl)

/-- `shrd r32, r32, imm8`. -/
def ShrdI32 (i : Instr) : Prop :=
  ∃ aw d r e, i = .regular aw .W32 (.shrd (.reg (.low d .W32)) (.low r .W32) (.imm8 e))

/-- `shrd r32, r32, cl`. -/
def ShrdCL32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.shrd (.reg (.low d .W32)) (.low r .W32) .cl)

theorem instrSim_sarI32 : InstrSimFor Enc.enc SarI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_imm_start (aw := aw) (d := d) (e := e) 7
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact sar32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_sarCL32 : InstrSimFor Enc.enc SarCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_cl_start (k := k) (aw := aw) (d := d) 7
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact sar32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rorI32 : InstrSimFor Enc.enc RorI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_imm_start (aw := aw) (d := d) (e := e) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact ror32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rorCL32 : InstrSimFor Enc.enc RorCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_cl_start (k := k) (aw := aw) (d := d) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact ror32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rclI32 : InstrSimFor Enc.enc RclI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_imm_start (aw := aw) (d := d) (e := e) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact rcl32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rclCL32 : InstrSimFor Enc.enc RclCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_cl_start (k := k) (aw := aw) (d := d) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact rcl32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rcrI32 : InstrSimFor Enc.enc RcrI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_imm_start (aw := aw) (d := d) (e := e) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact rcr32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rcrCL32 : InstrSimFor Enc.enc RcrCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_cl_start (k := k) (aw := aw) (d := d) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  rw [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact rcr32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rolCL32 : InstrSimFor Enc.enc RolCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_cl_start (k := k) (aw := aw) (d := d) 0
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  rw [← get_low32, shiftSpecX_eq 0 (Or.inl rfl)] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact rol32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shlCL32 : InstrSimFor Enc.enc ShlCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_cl_start (k := k) (aw := aw) (d := d) 4
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  rw [← get_low32, shiftSpecX_eq 4 (Or.inr (Or.inl rfl))] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact shl32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shrCL32 : InstrSimFor Enc.enc ShrCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := grp2_32_cl_start (k := k) (aw := aw) (d := d) 5
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d)
    (hR.regs.1 .rcx) hf
  rw [← get_low32, shiftSpecX_eq 5 (Or.inr (Or.inr rfl))] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact shr32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shldI32 : InstrSimFor Enc.enc ShldI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd32_imm_start true (k := k) (aw := aw) (d := d)
    (r := r) (e := e) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) hf
  simp only [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact shld32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shldCL32 : InstrSimFor Enc.enc ShldCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd32_cl_start true (k := k) (aw := aw) (d := d)
    (r := r) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) (hR.regs.1 .rcx) hf
  simp only [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact shld32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shrdI32 : InstrSimFor Enc.enc ShrdI32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd32_imm_start false (k := k) (aw := aw) (d := d)
    (r := r) (e := e) hbs hlen hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) hf
  simp only [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact shrd32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_shrdCL32 : InstrSimFor Enc.enc ShrdCL32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shxd32_cl_start false (k := k) (aw := aw) (d := d)
    (r := r) hbs hbytes hcan hR.mode hR.pc.1 (hR.regs.1 d) (hR.regs.1 r) (hR.regs.1 .rcx) hf
  simp only [← get_low32] at hpre
  have h32 : c6.toNat < 32 := by
    rw [hc6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact shrd32_sim hR hf hc6.symm h32 hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

end KrakenRefinement.Sim.Shift2
