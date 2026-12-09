import KrakenRefinement.Sim.Forms.AluImm.AluRI8
import KrakenRefinement.Sim.Forms.AluImm.Unary64
import KrakenRefinement.Model.Forms.AluImm.Inc8

/-!
# Stage C2 (B2 `AluImm`): `inc r8` (`Inc8` of the plan)

`Inc8`: `inc r8` for every low-byte register, encoded `[REX] FE /0` (`enc_inc8`; REX `40` for
spl..dil, `41` for r8b..r15b). Kraken adds 1 to the low byte, keeps CF, sets the other five flags
from the 8-bit result, and replaces the low byte; the model's `inc8_exec_run` does the same
(`addFlags8 a 1` with CF overwritten by the old CF, `mergeLow8`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm

namespace KrakenRefinement.Sim.AluImm

/-- `inc r8`. -/
def Inc8 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W8 (.inc (.reg (.low d .W8)))

/-- The encoder's bytes for `inc r8`. -/
theorem enc_inc8 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W8 (.inc (.reg (.low d .W8)))) = some bs) :
    bs = setccRex d ++ [0xFE, Enc.modrm 3 0 (Enc.regNum d)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.rmMod, Enc.regMod,
    Enc.withModRM, Enc.digit, Enc.regCode, Enc.lits, Enc.opsz] at he
  cases d <;>
  · simp [Enc.rex, Enc.regNum, Enc.firstFit, Enc.resolve, Enc.Piece.len] at he
    obtain ⟨-, rfl⟩ := he
    simp [setccRex, Enc.regNum]

theorem inc8_instrEffect [Host] (k : Nat) (aw : Width) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W8 (.inc (.reg (.low d .W8)))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W8) + 1) {
            cf := dat.status.cf
            af := ((dat.regs.get (.low d .W8) + 1).take 4).unsigned !=
              ((dat.regs.get (.low d .W8)).take 4).unsigned + 1,
            of := (dat.regs.get (.low d .W8) + 1).signed != (dat.regs.get (.low d .W8)).signed + 1 }
          regs := dat.regs.set64 d
            ((dat.regs.get64 d).replaceLow (dat.regs.get (.low d .W8) + 1)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- Kraken's 8-bit `inc` status, in the model's `addFlags8 a 1` shape with CF from `c`. -/
theorem inc_status8 (x : BitVec 8) (c : Bool) :
    StatusFlags.from_result (x + 1) {
      cf := c
      af := ((x + 1).take 4).unsigned != (x.take 4).unsigned + 1,
      of := (x + 1).signed != x.signed + 1 } =
    ⟨c, bitCount ((x + 1#8).toNat % 256) % 2 == 0,
      (x + 1#8).toNat % 16 != x.toNat % 16 + (1#8).toNat % 16, x + 1#8 == 0, (x + 1#8).msb,
      (x + 1#8).toInt != x.toInt + (1#8).toInt⟩ := by
  rw [status_from_result8]
  have e1 : (1#8) = (1 : BitVec 8) := rfl
  simp only [e1, BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, StatusFlags.mk.injEq, true_and]
  rw [Bool.eq_iff_iff, show BitVec.toInt (1 : BitVec 8) = 1 from rfl]
  simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not, and_true]
  rw [show (1 : BitVec 8).toNat % 16 = 1 from rfl]
  omega

theorem instrSim_inc8 : InstrSimFor Enc.enc Inc8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_inc8 hbs
  rw [inc8_instrEffect, get_low8] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, hf0, -⟩ := hR.flags
  obtain ⟨hmod, hreg, -⟩ := ri8_decode 0 (by decide) d
  obtain ⟨L, rx, pn, hl, hL, hi, hy, -, hrun⟩ := ri8_fetch (tl := []) hm hR.pc.1 (.inl rfl)
    (by simpa using hbs') hbytes hcan (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [List.length_nil, Nat.add_zero] at hl
  have hrun := hrun.trans (inc8_exec_run hm L (by omega) (fun j hj => hcan j (by omega)) pn hmod
    hreg hf hi (by rw [hy]; exact hR.regs.1 d))
  rw [hy, ← hl] at hrun
  generalize s.data.regs.get64 d = A at hrun hQ hC
  have hcf : _get_rflagsbits_cf f = bool_to_bits s.data.status.cf := by
    rw [_get_rflagsbits_cf, extractLsb_eq_ofBool, BitVec.getLsbD_eq_getElem (by omega), hf0]
    cases s.data.status.cf <;> rfl
  rw [addFlags8_eq, hcf, update_cf_updFlags, rflagsMerge_updFlags, mergeLow8_eq] at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl (inc_status8 _ _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluImm
