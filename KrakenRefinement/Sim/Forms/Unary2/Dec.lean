import KrakenRefinement.Sim.Forms.Unary2.Common
import KrakenRefinement.Model.Forms.Unary2.Dec

/-!
# Stage E2 (`Unary2`): `dec r64`, `dec r32`

* `Dec64`: `REX.W FF /1` on any 64-bit register;
* `Dec32`: `[REX.B] FF /1` on any 32-bit register (the result is zero-extended).
Kraken (`Sem:709-716`): `v := a - 1`, CF kept, AF := `v[3:0] ≠ a[3:0] - 1` (as integers),
OF := `v.signed ≠ a.signed - 1`, PF ZF SF from the result. The model (`x86_inc_dec_fe_ff`) takes
the sub flags of `a - 1` and then restores CF; `dec_status`, `dec_status32` prove the two equal.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Unary2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Unary2

/-- `dec r64`. -/
def Dec64 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W64 (.dec (.reg (.low d .W64)))

/-- `dec r32`. -/
def Dec32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.dec (.reg (.low d .W32)))

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (d : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem dec64_instrEffect :
    (instrEffect k (.regular aw .W64 (.dec (.reg (.low d .W64)))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get64 d - 1) {
            cf := dat.status.cf
            af := ((dat.regs.get64 d - 1).take 4).unsigned !=
              ((dat.regs.get64 d).take 4).unsigned - 1,
            of := (dat.regs.get64 d - 1).signed != (dat.regs.get64 d).signed - 1 }
          regs := dat.regs.set64 d (dat.regs.get64 d - 1) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem dec32_instrEffect :
    (instrEffect k (.regular aw .W32 (.dec (.reg (.low d .W32)))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) - 1) {
            cf := dat.status.cf
            af := ((dat.regs.get (.low d .W32) - 1).take 4).unsigned !=
              ((dat.regs.get (.low d .W32)).take 4).unsigned - 1,
            of := (dat.regs.get (.low d .W32) - 1).signed !=
              (dat.regs.get (.low d .W32)).signed - 1 }
          regs := dat.regs.set64 d ((dat.regs.get (.low d .W32) - 1).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

/-! ## Flags -/

/-- Kraken's 64-bit `dec` status, in the model's `subFlags a 1` shape with CF from `c`. -/
theorem dec_status (x : BitVec 64) (c : Bool) :
    StatusFlags.from_result (x - 1) {
      cf := c
      af := ((x - 1).take 4).unsigned != (x.take 4).unsigned - 1,
      of := (x - 1).signed != x.signed - 1 } =
    ⟨c, bitCount ((x - 1#64).toNat % 256) % 2 == 0,
      (((x - 1#64).toNat % 16 : Nat) : Int) != ((x.toNat % 16 : Nat) : Int) -
        (((1#64).toNat % 16 : Nat) : Int), x - 1#64 == 0, (x - 1#64).msb,
      (x - 1#64).toInt != x.toInt - (1#64).toInt⟩ := by
  rw [status_from_result]
  have e1 : (1#64) = (1 : BitVec 64) := rfl
  simp only [e1, BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, StatusFlags.mk.injEq, true_and]
  rw [show BitVec.toInt (1 : BitVec 64) = 1 from rfl, show (1 : BitVec 64).toNat % 16 = 1 from rfl]
  simp only [and_true]
  rfl

/-- Kraken's 32-bit `dec` status, in the model's `subFlags32 a 1` shape with CF from `c`. -/
theorem dec_status32 (x : BitVec 32) (c : Bool) :
    StatusFlags.from_result (x - 1) {
      cf := c
      af := ((x - 1).take 4).unsigned != (x.take 4).unsigned - 1,
      of := (x - 1).signed != x.signed - 1 } =
    ⟨c, bitCount ((x - 1#32).toNat % 256) % 2 == 0,
      (((x - 1#32).toNat % 16 : Nat) : Int) != ((x.toNat % 16 : Nat) : Int) -
        (((1#32).toNat % 16 : Nat) : Int), x - 1#32 == 0, (x - 1#32).msb,
      (x - 1#32).toInt != x.toInt - (1#32).toInt⟩ := by
  rw [status_from_result32]
  have e1 : (1#32) = (1 : BitVec 32) := rfl
  simp only [e1, BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, StatusFlags.mk.injEq, true_and]
  rw [show BitVec.toInt (1 : BitVec 32) = 1 from rfl, show (1 : BitVec 32).toNat % 16 = 1 from rfl]
  simp only [and_true]
  rfl

/-! ## The two forms -/

theorem instrSim_dec64 : InstrSimFor Enc.enc Dec64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary64 (h := hints k) (aw := aw) (d := d) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k)
    (i := .regular aw .W64 (.dec (.reg (.low d .W64)))) 0xfe 0xff 1 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [dec64_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, hf0, -⟩ := hR.flags
  subst hbs'
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode 1 (by omega) d
  have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
  have hns : x86_decode_sib_p (Enc.modrm 3 1 (Enc.regNum d)).toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  have hrun := (fde_rex_modrm_run hm hR.pc.1 (fun j hj => hcan j (by simp; omega)) h0 h1 h2
    (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns).trans
    (dec64_exec_run hm 3 (by omega) (fun j hj => hcan j (by simp; omega)) 1#4
      (rexw_facts _ hr1 hr2) hmod hreg hf (by rw [hd]; exact hR.regs.1 d))
  rw [hd] at hrun
  generalize s.data.regs.get64 d = A at hrun hQ hC
  have hcf : _get_rflagsbits_cf f = bool_to_bits s.data.status.cf := by
    rw [_get_rflagsbits_cf, extractLsb_eq_ofBool, BitVec.getLsbD_eq_getElem (by omega), hf0]
    cases s.data.status.cf <;> rfl
  rw [decFlags, subFlags_eq, hcf, update_cf_updFlags, rflagsMerge_updFlags,
    show A - 1#64 = A - 1 from rfl] at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl (dec_status A _) rfl rfl
    (by simp [← hlen, ← hpc]) hC.1

theorem instrSim_dec32 : InstrSimFor Enc.enc Dec32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary32 (h := hints k) (aw := aw) (d := d) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k)
    (i := .regular aw .W32 (.dec (.reg (.low d .W32)))) 0xfe 0xff 1 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [dec32_instrEffect, get_low32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, hf0, -⟩ := hR.flags
  obtain ⟨hmod, hreg, -, -⟩ := rm32_decode 1 (by omega) d
  obtain ⟨rx, pn, hL, hw, hy, hfetch⟩ := unary32_fetch hm hR.pc.1 (by omega) hbs' hbytes hcan
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrun := hfetch.trans (dec32_exec_run hm bs.length (by omega) hcan pn hw hmod hreg hf
    (by rw [hy]; exact hR.regs.1 d))
  rw [hy] at hrun
  generalize s.data.regs.get64 d = A at hrun hQ hC
  have hcf : _get_rflagsbits_cf f = bool_to_bits s.data.status.cf := by
    rw [_get_rflagsbits_cf, extractLsb_eq_ofBool, BitVec.getLsbD_eq_getElem (by omega), hf0]
    cases s.data.status.cf <;> rfl
  rw [decFlags32, subFlags32_eq, hcf, update_cf_updFlags, rflagsMerge_updFlags] at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl (dec_status32 _ _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Unary2
