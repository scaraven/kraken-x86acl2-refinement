import KrakenRefinement.Sim.Forms.AluReg.Cmov
import KrakenRefinement.Sim.Lib.AluRR32
import KrakenRefinement.Model.Forms.Reg32.Cmov

/-!
# Batch `Reg32` (EXTEND-ABC A-16): `cmovcc r32, r32`

The encoder emits `[REX] 0F 40+cc /r` (REX without W only for r8d..r15d, `enc_cmov32`). Kraken
writes `src` when the condition holds and `s.regs.get dst` otherwise, both at 32 bits, so the
destination is zero-extended either way; the model's `x86_cmovcc` at operand size 4 does the same
(`cmov32_exec_run`). Unlike `Cmov64` the false branch is a register write, so both branches
close with `sim_gpr_rip`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg
open KrakenRefinement.Model.Reg32 KrakenRefinement.Sim.AluReg

namespace KrakenRefinement.Sim.Reg32

/-- `cmovcc r32, r32`. -/
def Cmov32 (i : Instr) : Prop :=
  ∃ aw cc d r, i = .regular aw .W32 (.cmovcc cc (.low d .W32) (.reg (.low r .W32)))

/-- The encoder's bytes for `cmovcc r32, r32`. -/
theorem enc_cmov32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {cc : CondCode}
    {d r : Reg64} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W32 (.cmovcc cc (.low d .W32) (.reg (.low r .W32)))) = some bs) :
    bs = rex32 d r ++ [0x0F, (0x40 + UInt8.ofNat (Enc.ccNum cc)),
      Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.rmMod, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits] at he
  have e1 : ∀ x : Reg64,
      @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num)
        = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_or, e1, rexOpt_eq] at he
  rcases rex32_cases d r with hx | hx <;> rw [hx] <;> simp only [rex32] at hx <;> rw [hx] at he <;>
    simp [Enc.firstFit, Enc.resolve] at he <;> exact he.2.symm

theorem cmov32_instrEffect [Host] (k : Nat) (aw : Width) (cc : CondCode) (d r : Reg64)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.cmovcc cc (.low d .W32) (.reg (.low r .W32)))) dat).All P ↔
    P ⟨{ dat with
          regs := dat.regs.set64 d
            ((if cc.interp dat.status then dat.regs.get (.low r .W32)
              else dat.regs.get (.low d .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-- `cmovcc r32, r32` simulates. Both outcomes write the destination: the source when the
condition holds, the destination's own low half otherwise (zero-extended on both sides). -/
theorem instrSim_cmov32 : InstrSimFor Enc.enc Cmov32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, cc, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_cmov32 (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (n := (ctxAt Enc.enc hints k).size) (h := hints k) (aw := aw) (cc := cc) (d := d) (r := r) hbs
  rw [cmov32_instrEffect, get_low32, get_low32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hcond := ccHolds_ccNum cc hR.flags hf
  obtain ⟨o1, o2, o3⟩ := cmov_opcode cc
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc, ← hlen]
  obtain ⟨hmod, hno, hyes⟩ := alu32_decode d r
  have post : ∀ (L : Nat) (rx : BitVec 8) (pn : BitVec 4), L ≤ 2 → bs.length = L + 2 →
      logbitp_bits 3 rx = false →
      regOfIdx (reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec)
        rx 0#2) = r →
      regOfIdx (reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec)
        rx 2#2) = d →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 L)]? =
        some (0x40 + UInt8.ofNat (Enc.ccNum cc)).toBitVec →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (L + 1))]? =
        some (Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)).toBitVec →
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (s.pc.toBitVec.setWidth 48)
          ((s.pc.toBitVec + BitVec.ofNat 64 L).setWidth 48) (pfOf 0x0F#8 pn) rx 0x0F#8 0#8
          0#8).run σ →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro L rx pn hL2 hl hw hy hx h2 h3 hfde
    have hexec := cmov32_exec_run hm hrip L (by omega) (fun j hj => hcan j (by omega)) pn h2 h3
      o1 o2 hmod hw (by rw [hy]; exact hR.regs.1 r) (by rw [hx]; exact hR.regs.1 d) hf
    rw [o3, hcond, hx, ← hl, hnext] at hexec
    have hrun := hfde.trans
      ((congrArg (EStateM.run · σ) (dispatch_0F _ _ _ _ _ _ _)).trans hexec)
    have hv : (if cc.interp s.data.status then (s.data.regs.get64 r).setWidth 32
        else (s.data.regs.get64 d).setWidth 32).setWidth 64 =
        (if cc.interp s.data.status then (s.data.regs.get64 r).setWidth 32
        else (s.data.regs.get64 d).setWidth 32).zeroExtend 64 := rfl
    rw [hv] at hrun
    exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl rfl hC.1
  have hb' := bytes_getD hbytes
  rcases rex32_cases d r with hx | hx
  · obtain ⟨hy, hx'⟩ := hno hx
    rw [hx, List.nil_append] at hbs'
    have hl : bs.length = 3 := by rw [hbs']; rfl
    have h0 := hb' 0 (by omega); have h1 := hb' 1 (by omega); have h2 := hb' 2 (by omega)
    rw [hbs'] at h0 h1 h2
    exact post 1 0#8 0#4 (by omega) hl (by decide) hy hx' (by simpa using h1) (by simpa using h2)
      (fde_plain_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0) (by decide)
        (by decide) (by decide) (by decide) (by decide))
  · obtain ⟨h1', h2', hw, hy, hx'⟩ := hyes hx
    rw [hx] at hbs'
    have hl : bs.length = 4 := by rw [hbs']; rfl
    have h0 := hb' 0 (by omega); have h1 := hb' 1 (by omega)
    have h2 := hb' 2 (by omega); have h3 := hb' 3 (by omega)
    rw [hbs'] at h0 h1 h2 h3
    exact post 2 _ 1#4 (by omega) hl hw hy hx' (by simpa using h2) (by simpa using h3)
      (fde_rex_plain_run hm hrip (fun j hj => hcan j (by omega)) (by simpa using h0)
        (by simpa using h1) h1' h2' (by decide) (by decide) (by decide) (by decide) (by decide))

end KrakenRefinement.Sim.Reg32
