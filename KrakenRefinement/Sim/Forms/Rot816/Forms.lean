import KrakenRefinement.Sim.Forms.Rot816.Sim
import KrakenRefinement.Sim.Forms.Rot816.Classify

/-!
# Stage E7 (`S_rot816`): the forms

`rol`, `ror`, `rcl`, `rcr` of a low byte or word register (`r8`: al..dil, r8b..r15b; `r16`) by a
literal count `.imm8 (.int64 c)` whose masked count `rotCount c` (Kraken's: the low byte, masked
to 5 bits) is at most the rotation width: 8 or 16 for `rol`/`ror`, 9 or 17 for `rcl`/`rcr`.
Encodings `[REX] D0/C0 /k [ib]` and `66 [REX] D1/C1 /k [ib]`. Larger counts are excluded
because the model computed a wrong value there (I-6; `Sim/Forms/Rot816/Excluded.lean`); `%cl`
counts are excluded because their value is not static. Since the round 4 stage P4 translator fix
the batch `S_rot816X` (`Sim/Forms/Rot816X.lean`) has every count and the `%cl` forms.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Model.Rot816
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.Shift2

namespace KrakenRefinement.Sim.Rot816

/-- Kraken's masked count of a literal count below 64 bits is `rotCount`. -/
theorem interpMasked_int64 [Host] (k : Nat) (dat : MachineData) (c : Int64) (w : Width)
    (hw : w ≠ .W64) :
    (ShiftCountExpr.imm8 (.int64 c)).interpMasked dat
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ w = rotCount c := by
  cases w <;> first | exact absurd rfl hw | rfl

/-- `rol r8, imm8` with a literal count whose masked value is at most 8. -/
def RolI8 (i : Instr) : Prop :=
  ∃ aw d c, i = .regular aw .W8 (.rol (.reg (.low d .W8)) (.imm8 (.int64 c))) ∧
    rotCount c ≤ 8

/-- `ror r8, imm8` with a literal count whose masked value is at most 8. -/
def RorI8 (i : Instr) : Prop :=
  ∃ aw d c, i = .regular aw .W8 (.ror (.reg (.low d .W8)) (.imm8 (.int64 c))) ∧
    rotCount c ≤ 8

/-- `rcl r8, imm8` with a literal count whose masked value is at most 9. -/
def RclI8 (i : Instr) : Prop :=
  ∃ aw d c, i = .regular aw .W8 (.rcl (.reg (.low d .W8)) (.imm8 (.int64 c))) ∧
    rotCount c ≤ 9

/-- `rcr r8, imm8` with a literal count whose masked value is at most 9. -/
def RcrI8 (i : Instr) : Prop :=
  ∃ aw d c, i = .regular aw .W8 (.rcr (.reg (.low d .W8)) (.imm8 (.int64 c))) ∧
    rotCount c ≤ 9

/-- `rol r16, imm8` with a literal count whose masked value is at most 16. -/
def RolI16 (i : Instr) : Prop :=
  ∃ aw d c, i = .regular aw .W16 (.rol (.reg (.low d .W16)) (.imm8 (.int64 c))) ∧
    rotCount c ≤ 16

/-- `ror r16, imm8` with a literal count whose masked value is at most 16. -/
def RorI16 (i : Instr) : Prop :=
  ∃ aw d c, i = .regular aw .W16 (.ror (.reg (.low d .W16)) (.imm8 (.int64 c))) ∧
    rotCount c ≤ 16

/-- `rcl r16, imm8` with a literal count whose masked value is at most 17. -/
def RclI16 (i : Instr) : Prop :=
  ∃ aw d c, i = .regular aw .W16 (.rcl (.reg (.low d .W16)) (.imm8 (.int64 c))) ∧
    rotCount c ≤ 17

/-- `rcr r16, imm8` with a literal count whose masked value is at most 17. -/
def RcrI16 (i : Instr) : Prop :=
  ∃ aw d c, i = .regular aw .W16 (.rcr (.reg (.low d .W16)) (.imm8 (.int64 c))) ∧
    rotCount c ≤ 17

theorem instrSim_rolI8 : InstrSimFor Enc.enc RolI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, c, rfl, hb⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := .int64 c) 0
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  have hb' : c6.toNat ≤ 8 := by
    rw [hc6, interpMasked_int64 _ _ _ _ (by decide)]; exact hb
  exact rol8_sim hR hf hc6.symm hb' hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rorI8 : InstrSimFor Enc.enc RorI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, c, rfl, hb⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := .int64 c) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  have hb' : c6.toNat ≤ 8 := by
    rw [hc6, interpMasked_int64 _ _ _ _ (by decide)]; exact hb
  exact ror8_sim hR hf hc6.symm hb' hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rclI8 : InstrSimFor Enc.enc RclI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, c, rfl, hb⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := .int64 c) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  have hb' : c6.toNat ≤ 9 := by
    rw [hc6, interpMasked_int64 _ _ _ _ (by decide)]; exact hb
  exact rcl8_sim hR hf hc6.symm hb' hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rcrI8 : InstrSimFor Enc.enc RcrI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, c, rfl, hb⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot8_imm_start (aw := aw) (d := d) (e := .int64 c) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low8] at hpre
  have hb' : c6.toNat ≤ 9 := by
    rw [hc6, interpMasked_int64 _ _ _ _ (by decide)]; exact hb
  exact rcr8_sim hR hf hc6.symm hb' hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rolI16 : InstrSimFor Enc.enc RolI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, c, rfl, hb⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := .int64 c) 0
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  have hb' : c6.toNat ≤ 16 := by
    rw [hc6, interpMasked_int64 _ _ _ _ (by decide)]; exact hb
  exact rol16_sim hR hf hc6.symm hb' hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rorI16 : InstrSimFor Enc.enc RorI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, c, rfl, hb⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := .int64 c) 1
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  have hb' : c6.toNat ≤ 16 := by
    rw [hc6, interpMasked_int64 _ _ _ _ (by decide)]; exact hb
  exact ror16_sim hR hf hc6.symm hb' hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rclI16 : InstrSimFor Enc.enc RclI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, c, rfl, hb⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := .int64 c) 2
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  have hb' : c6.toNat ≤ 17 := by
    rw [hc6, interpMasked_int64 _ _ _ _ (by decide)]; exact hb
  exact rcl16_sim hR hf hc6.symm hb' hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

theorem instrSim_rcrI16 : InstrSimFor Enc.enc RcrI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, c, rfl, hb⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨c6, hc6, idx, rex, hidx, hpre⟩ := rot16_imm_start (aw := aw) (d := d) (e := .int64 c) 3
    (by unfold Digit; decide) (fun _ _ _ => rfl) hbs hlen hbytes hcan hR.mode hR.pc.1
    (hR.regs.1 d) hf
  rw [← get_low16] at hpre
  have hb' : c6.toNat ≤ 17 := by
    rw [hc6, interpMasked_int64 _ _ _ _ (by decide)]; exact hb
  exact rcr16_sim hR hf hc6.symm hb' hidx (hcan _ (Nat.le_refl _)) (by simp [← hlen, ← hpc])
    hpre hstep

end KrakenRefinement.Sim.Rot816
