import KrakenRefinement.Sim.Forms.NarrowShift.Sim

/-!
# Stage S6 (`S_narrowShift`): the forms

`sar`, `shl`, `shr` of a low byte register (`al`..`dil`, `r8b`..`r15b`) or a 16-bit register by an
immediate count (any count expression) or by `cl`, the cells of EXTEND-ABC §1.7's shift row not
proved before: `sar` at 8 and 16 bits (immediate and `cl`), `shl`/`shr` at 16 bits (immediate and
`cl`), `shl`/`shr` at 8 bits by `cl` (`shl`/`shr r8, imm8` are stage C2's `ShlI8`, `ShrI8`). Every
count is admitted: the hardware sweep (`test/hw/s6/`) found the model, Kraken and the CPU in
agreement at every masked count 0..31, and the simulations cover every count class. The high-byte
registers `ah`..`bh` are not admitted (the decode lemmas cover low-byte registers only).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816 KrakenRefinement.Model.NarrowShift
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2 KrakenRefinement.Sim.Rot816

namespace KrakenRefinement.Sim.NarrowShift

/-- `sar r8, imm8` (low byte registers). -/
def SarI8 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W8 (.sar (.reg (.low d .W8)) (.imm8 e))

/-- `sar r8, cl` (low byte registers). -/
def SarCL8 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W8 (.sar (.reg (.low d .W8)) .cl)

/-- `shl r8, cl` (low byte registers). -/
def ShlCL8 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W8 (.shl (.reg (.low d .W8)) .cl)

/-- `shr r8, cl` (low byte registers). -/
def ShrCL8 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W8 (.shr (.reg (.low d .W8)) .cl)

/-- `sar r16, imm8`. -/
def SarI16 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W16 (.sar (.reg (.low d .W16)) (.imm8 e))

/-- `sar r16, cl`. -/
def SarCL16 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W16 (.sar (.reg (.low d .W16)) .cl)

/-- `shl r16, imm8`. -/
def ShlI16 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W16 (.shl (.reg (.low d .W16)) (.imm8 e))

/-- `shl r16, cl`. -/
def ShlCL16 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W16 (.shl (.reg (.low d .W16)) .cl)

/-- `shr r16, imm8`. -/
def ShrI16 (i : Instr) : Prop :=
  ∃ aw d e, i = .regular aw .W16 (.shr (.reg (.low d .W16)) (.imm8 e))

/-- `shr r16, cl`. -/
def ShrCL16 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W16 (.shr (.reg (.low d .W16)) .cl)

theorem instrSim_sarI8 : InstrSimFor Enc.enc SarI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := e) 7
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  exact sar8_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_sarCL8 : InstrSimFor Enc.enc SarCL8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_cl_start (aw := aw) (d := d) 7
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low8] at hpre
  exact sar8_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shlCL8 : InstrSimFor Enc.enc ShlCL8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_cl_start (aw := aw) (d := d) 4
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low8] at hpre
  rw [shiftSpecX_eq 4 (by decide)] at hpre
  exact shl8_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shrCL8 : InstrSimFor Enc.enc ShrCL8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift8_cl_start (aw := aw) (d := d) 5
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low8] at hpre
  rw [shiftSpecX_eq 5 (by decide)] at hpre
  exact shr8_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_sarI16 : InstrSimFor Enc.enc SarI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := e) 7
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  exact sar16_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_sarCL16 : InstrSimFor Enc.enc SarCL16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift16_cl_start (aw := aw) (d := d) 7
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low16] at hpre
  exact sar16_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shlI16 : InstrSimFor Enc.enc ShlI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := e) 4
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  exact shl16_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shlCL16 : InstrSimFor Enc.enc ShlCL16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift16_cl_start (aw := aw) (d := d) 4
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low16] at hpre
  exact shl16_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shrI16 : InstrSimFor Enc.enc ShrI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := e) 5
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  exact shr16_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

theorem instrSim_shrCL16 : InstrSimFor Enc.enc ShrCL16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := shift16_cl_start (aw := aw) (d := d) 5
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) (hR.regs.1 .rcx) hf
  rw [← get_low16] at hpre
  exact shr16_sim hR hf hc6.symm hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc]) hpre
    hstep

end KrakenRefinement.Sim.NarrowShift
