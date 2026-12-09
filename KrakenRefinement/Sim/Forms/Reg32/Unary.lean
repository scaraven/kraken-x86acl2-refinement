import KrakenRefinement.Sim.Forms.AluImm.Unary64
import KrakenRefinement.Sim.Forms.AluReg.Alu32
import KrakenRefinement.Sim.Forms.AluImm.AluRI32
import KrakenRefinement.Model.Forms.Reg32.Unary

/-!
# Batch `Reg32` (EXTEND-ABC A-16): `not r32` and `inc r32`

The encoder emits `[REX] F7 /2` and `[REX] FF /0` (`unaryOp`, register operand), with a REX
byte (no W) only for r8d..r15d (`enc_unary32`). The decode is `ri32_fetch` with an empty tail,
the model runs are `not32_exec_run`/`inc32_exec_run` (`Model/Forms/Reg32/Unary.lean`), and the
proofs follow `instrSim_not64`/`instrSim_inc64` (`Sim/Forms/AluImm/Unary64.lean`). Kraken
writes the 32-bit result zero-extended; `inc` keeps CF (`update_cf_updFlags`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.AluReg
open KrakenRefinement.Model.Reg32
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.AluReg

namespace KrakenRefinement.Sim.Reg32

/-- The encoder's bytes for a 32-bit unary group operation on a register. -/
theorem enc_unary32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {i : Instr} (op8 op : UInt8) (dg : Nat) (hdg : dg < 8) {d : Reg64} {bs : List UInt8}
    (hop : ∀ L a h, Enc.encodeAt L a h i = Enc.unaryOp op8 op dg aw h (.reg (.low d .W32)) >>=
      Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    bs = rex32 .rax d ++ [op, Enc.modrm 3 dg (Enc.regNum d)] := by
  have hdg' : ¬ 8 ≤ dg := by omega
  simp only [Enc.encode, hop L a h, Enc.unaryOp, Enc.withModRM, Enc.rmMod, Enc.digit, Enc.regCode,
    Enc.regMod, Enc.opsz, Enc.lits] at he
  cases d <;>
  · simp [Enc.rex, Enc.regNum, hdg', Enc.firstFit, Enc.resolve, Enc.Piece.len,
      ] at he
    obtain ⟨-, rfl⟩ := he
    simp [rexOpt, Enc.regNum, rexB]


/-- `not r32`. -/
def Not32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.not (.reg (.low d .W32)))

theorem not32_instrEffect [Host] (k : Nat) (aw : Width) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.not (.reg (.low d .W32)))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d ((~~~dat.regs.get (.low d .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- `not r32` simulates. -/
theorem instrSim_not32 : InstrSimFor Enc.enc Not32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary32 (h := hints k) (aw := aw) (d := d) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k) 0xf6 0xf7 2 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [not32_instrEffect, get_low32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨L, rx, pn, hl, hL, hw, hy, -, hrun⟩ := ri32_fetch (tl := []) (k := 2) hm hR.pc.1
    (by omega) (by simpa using hbs') hbytes hcan (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hmod := (rm32_decode 2 (by omega) d).1
  have hreg := (rm32_decode 2 (by omega) d).2.1
  rw [show (0xf7 : UInt8).toBitVec = 0xF7#8 from rfl] at hrun
  rw [not32_exec_run hm L (by omega) (fun j hj => hcan j (by simp at hl; omega)) pn hw hmod hreg hf
    (by rw [hy]; exact hR.regs.1 d), hy] at hrun
  simp only [List.length_nil, Nat.add_zero] at hl
  rw [← hl] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [← hlen, ← hpc]) hC.1

/-- `inc r32`. -/
def Inc32 (i : Instr) : Prop :=
  ∃ aw d, i = .regular aw .W32 (.inc (.reg (.low d .W32)))

theorem inc32_instrEffect [Host] (k : Nat) (aw : Width) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.inc (.reg (.low d .W32)))) dat).All P ↔
    P ⟨{ dat with
          status := .from_result (dat.regs.get (.low d .W32) + 1) {
            cf := dat.status.cf
            af := ((dat.regs.get (.low d .W32) + 1).take 4).unsigned !=
              ((dat.regs.get (.low d .W32)).take 4).unsigned + 1,
            of := (dat.regs.get (.low d .W32) + 1).signed !=
              (dat.regs.get (.low d .W32)).signed + 1 }
          regs := dat.regs.set64 d ((dat.regs.get (.low d .W32) + 1).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- Kraken's `inc` status at 32 bits, in the shape of `addFlags32 x 1` with CF from `c`. -/
theorem inc32_status (x : BitVec 32) (c : Bool) :
    StatusFlags.from_result (x + 1) {
      cf := c
      af := ((x + 1).take 4).unsigned != (x.take 4).unsigned + 1,
      of := (x + 1).signed != x.signed + 1 } =
    ⟨c, bitCount ((x + 1).toNat % 256) % 2 == 0,
      (x + 1).toNat % 16 != x.toNat % 16 + (1 : BitVec 32).toNat % 16, x + 1 == 0, (x + 1).msb,
      (x + 1).toInt != x.toInt + (1 : BitVec 32).toInt⟩ := by
  rw [status_from_result32]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, StatusFlags.mk.injEq, true_and]
  rw [Bool.eq_iff_iff, show BitVec.toInt (1 : BitVec 32) = 1 from rfl]
  simp only [bne_iff_ne, ne_eq, Decidable.not_iff_not, and_true]
  rw [show (1 : BitVec 32).toNat % 16 = 1 from rfl]
  omega

/-- `inc r32` simulates. -/
theorem instrSim_inc32 : InstrSimFor Enc.enc Inc32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_unary32 (h := hints k) (aw := aw) (d := d) (L := inferInstance)
    (a := Host.addrOf k) (n := Host.layout.instrSize k) 0xfe 0xff 0 (by omega)
    (fun _ _ _ => rfl) hbs
  rw [inc32_instrEffect, get_low32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  obtain ⟨f, hf, hf0, -⟩ := hR.flags
  obtain ⟨L, rx, pn, hl, hL, hw, hy, -, hrun⟩ := ri32_fetch (tl := []) (k := 0) hm hR.pc.1
    (by omega) (by simpa using hbs') hbytes hcan (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hmod := (rm32_decode 0 (by omega) d).1
  have hreg := (rm32_decode 0 (by omega) d).2.1
  rw [show (0xff : UInt8).toBitVec = 0xFF#8 from rfl] at hrun
  rw [inc32_exec_run hm L (by omega) (fun j hj => hcan j (by simp at hl; omega)) pn hw hmod hreg
    hf (by rw [hy]; exact hR.regs.1 d), hy] at hrun
  simp only [List.length_nil, Nat.add_zero] at hl
  rw [← hl] at hrun
  generalize s.data.regs.get64 d = A at hrun hQ hC
  have hcf : _get_rflagsbits_cf f = bool_to_bits s.data.status.cf := by
    rw [_get_rflagsbits_cf, extractLsb_eq_ofBool, BitVec.getLsbD_eq_getElem (by omega), hf0]
    cases s.data.status.cf <;> rfl
  rw [addFlags32, hcf, update_cf_updFlags, rflagsMerge_updFlags] at hrun
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ _ hrun hQ rfl rfl (inc32_status _ _) rfl rfl
    (by simp [← hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Reg32
