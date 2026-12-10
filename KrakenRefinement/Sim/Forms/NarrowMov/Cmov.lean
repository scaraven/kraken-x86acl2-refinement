import KrakenRefinement.Sim.Forms.NarrowMov.Forms
import KrakenRefinement.Sim.Forms.AluReg.Cmov
import KrakenRefinement.Model.Forms.NarrowMov.Cmov

/-!
# Stage T3: `cmovcc r16, r16`

`Cmov16RR`: `cmovcc d, r` on two 16-bit registers, every condition. The encoder emits
`66 [REX] 0F 40+cc /r`. Kraken (`Sem:640-643`) writes `if cc then r else d` into the low word of
`d` (the upper 48 bits kept either way); the model (`ncmov16_exec_run`) writes the low word when
the condition holds and nothing otherwise. No flag is written.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.AluReg
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.AluReg KrakenRefinement.Sim.NarrowImul

namespace KrakenRefinement.Sim.NarrowMov

/-- `cmovcc d, r` on 16-bit registers. -/
def Cmov16RR (i : Instr) : Prop :=
  ∃ (aw : Width) (cc : CondCode) (d r : Reg .W16), i = .regular aw .W16 (.cmovcc cc d (.reg r))

theorem cmov16RR_instrEffect [Host] (k : Nat) (aw : Width) (cc : CondCode) (d r : Reg .W16)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W16 (.cmovcc cc d (.reg r))) dat).All P ↔
    P ⟨{ dat with
          regs := dat.regs.set d (if cc.interp dat.status then dat.regs.get r else dat.regs.get d) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem cmov_66 (cc : CondCode) (n : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit
        (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec (NopAlign.pf66 0x0F#8 n))
      (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec = true := by
  revert n; cases cc <;> decide

theorem set_get_self16 (m : Reg64s) (d : Reg .W16) : m.set d (m.get d) = m := by
  cases d with
  | low b w =>
    change m.set64 b ((m.get64 b).replaceLow (((m.get64 b).drop 0).take 16)) = m
    have : (m.get64 b).replaceLow (((m.get64 b).drop 0).take 16) = m.get64 b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.replaceLow, BitVec.take, BitVec.drop]
      rw [BitVec.getLsbD_append]
      by_cases h : i < 16
      · simp [h]
      · change i < 64 at hi
        simp [h, show i - 16 < 48 by omega, show 16 + (i - 16) = i by omega]
    rw [this]; cases b <;> rfl

theorem cmov16_op (cc : CondCode) :
    0x40 ≤ (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec.toNat ∧
    (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec.toNat ≤ 0x4F ∧
    (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec.setWidth 4 = BitVec.ofNat 4 (Enc.ccNum cc) ∧
    ((UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec == 32#8 ||
      ((UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec == 33#8 ||
      ((UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec == 34#8 ||
      (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec == 35#8))) = false := by
  cases cc <;> decide

variable [SailChoice]

theorem dispatch_cmovcc_run' {pm sr tr pf mp rex op modrm sib} (h1 : 0x40 ≤ op.toNat)
    (h2 : op.toNat ≤ 0x4F) (hlck : _get_prefixes_lck pf = 0) (σ : XState) :
    (two_byte_opcode_execute pm sr tr pf mp rex op modrm sib).run σ =
      (x86_cmovcc pm sr tr pf rex op modrm sib).run σ := by
  rw [dispatch_cmovcc _ _ _ _ _ _ _ _ _ h1 h2, hlck]; simp

omit [SailChoice] in
theorem instrSim_cmov16RR : InstrSimFor Enc.enc Cmov16RR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, cc, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbsq⟩ := enc_rr (rc := Enc.regCode d) (r := r) (pre := [0x66]) (W := false)
    (opc := [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)])
    (by simp [Enc.encodeAt, Enc.operationForms, Enc.opsz, Enc.rmMod]) hbs
  rw [cmov16RR_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨o1, o2, o3, o4⟩ := cmov16_op cc
  obtain ⟨hW, hRb, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨hmod, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regCode d).num (Enc.regCode r).num
    (by decide)
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  obtain ⟨pf, mp, hlck, hadr, hseg, hopr, hfde⟩ := decode_66_0f hm hR.pc.1 hrx
    (by rw [hbsq]; simp) hbytes hcan hmod (cmov_66 cc) o4
  have hcd : NCorr .W16 d (reg_index (_get_modr_m_reg
      (Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num).toBitVec) (rxv rx) 2#2) (rxv rx) := by
    rw [hreg]
    exact ncorr_enc (.inr rfl) d (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hcr : NCorr .W16 r (reg_index (_get_modr_m_r_m
      (Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num).toBitVec) (rxv rx) 0#2) (rxv rx) := by
    rw [hrm]
    exact ncorr_enc (.inr rfl) r (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hL : bs.length ≤ 15 := by rw [hbsq]; simp; omega
  have hexec := ncmov16_exec_run hm bs.length hL hcan hadr hseg hopr hW o1 o2 hmod
    (hcr.read σ s.data.regs (hA _)) hf (hcd.write σ s.data.regs _ hlog (hA _))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  have hrun := hfde.trans ((dispatch_cmovcc_run' o1 o2 hlck σ).trans hexec)
  rw [o3, ccHolds_ccNum cc hR.flags hf] at hrun
  cases hcc : cc.interp s.data.status
  · simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hrun hQ hC
    rw [set_get_self16] at hQ hC
    exact sim_rip hR hrun hQ rfl (by simp [hlen, ← hpc]) hC.1
  · simp only [hcc, ↓reduceIte] at hrun hQ hC
    exact sim_gpr_rip hR d.base hrun hQ
      (by simp only; rw [set_narrow (.inr rfl), sw_sw (.inr rfl)]) rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.NarrowMov
