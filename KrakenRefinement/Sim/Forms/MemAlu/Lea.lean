import KrakenRefinement.Model.Forms.MemAlu.Core
import KrakenRefinement.Sim.Forms.MemAlu.Enc
import KrakenRefinement.Sim.Forms.MovIdx

/-!
# B3 `MemAlu`: `lea r64, [b + e]` and `lea r64, [b + x*s + e]` (`Lea64`)

`REX.W 8d /r` with a base+disp (`MemShape`, `memOperand`) or base+index (`MemShapeIdx`,
`memOperandIdx`) operand. Neither side accesses memory: Kraken writes the address
(`AddrExpr.interp` at address size 64) to the register; the model writes the effective address
of `x86_effective_addr` (`lea_mem_run`). The `[rip + e]` shape is `LeaRip` (`S_lib2`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.MemAlu

namespace KrakenRefinement.Sim.MemAlu

/-- `lea r64, [b + e]`, address size 64. -/
def Lea64BD (i : Instr) : Prop :=
  ∃ d b e, i = .regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), none, e⟩)

/-- `lea r64, [b + x*s + e]`, address size 64. -/
def Lea64BI (i : Instr) : Prop :=
  ∃ d b x s e, i = .regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), some ⟨x, s⟩, e⟩)

/-- `lea r64, m` with `m` base+disp or base+index (the plan's `Lea64`). -/
def Lea64 (i : Instr) : Prop := Lea64BD i ∨ Lea64BI i

/-! ## Kraken side -/

theorem leaBD_instrEffect [Host] (k : Nat) (d b : Reg64) (e : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), none, e⟩)) dat).All
        P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (krAddr dat.regs b e
          ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

theorem leaBI_instrEffect [Host] (k : Nat) (d b x : Reg64) (s : Width) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), some ⟨x, s⟩, e⟩))
        dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (krAddrIdx dat.regs b x s e
          ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

/-! ## The obligations -/

theorem instrSim_lea64BD : InstrSimFor Enc.enc Lea64BD := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_lea (h := hints k) hbs
  rw [leaBD_instrEffect, krAddr_eq, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShape_prefix hshape)
  obtain ⟨hr1, hr2⟩ := rex_bounds d b
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperand hm hrip hshape hbytes hcan (hR.regs.1 b)
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x8D#8 := hb1
  obtain ⟨hrun⟩ : Nonempty ((x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs d (s.data.regs.get64 b +
          (e.interp! ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toBitVec)).insert .rip
            (s.pc.toBitVec + BitVec.ofNat 64 bs.length) }) := by
    rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
    · obtain ⟨hrm4, -, -⟩ := modrm_rm md hmd d b h4
      have hns : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false =
          false := by simp [x86_decode_sib_p, hrm4]
      have hdec := fde_rex_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns
      have := lea_mem_run hm (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2 hmod3 hea
      rw [← hl, modrm_reg md hmd d b] at this
      exact ⟨this⟩
    · obtain ⟨hrm, -, -, -, -⟩ := modrm_sib md hmd d b h4
      have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false =
          true := by
        have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec == 3#2) =
            false := by simpa using hmod3
        simp [x86_decode_sib_p, hrm, this]
      have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have := lea_mem_run hm (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2 hmod3 hea
      rw [← hl, modrm_reg md hmd d b] at this
      exact ⟨this⟩
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [← hpc]) hC.1

theorem instrSim_lea64BI : InstrSimFor Enc.enc Lea64BI := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, x, sc, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, -, hshape⟩ := enc_lea_idx (h := hints k) hbs
  rw [leaBI_instrEffect, krAddrIdx_eq, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShapeIdx_prefix hshape)
  obtain ⟨hr1, hr2⟩ : 0x48 ≤ (rexRXB d x b).toBitVec.toNat ∧
      (rexRXB d x b).toBitVec.toNat ≤ 0x4F := rexB_bounds _ _ _
  obtain ⟨md, n, hmd, hn, hl, hb2, hb3, hmod3, hea⟩ :=
    memOperandIdx hm hrip hshape hx hbytes hcan (hR.regs.1 b) (hR.regs.1 x)
  obtain ⟨-, hreg, hrm⟩ := modrm4_fields md (Enc.regNum d)
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x8D#8 := hb1
  have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) 4).toBitVec false = true := by
    have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) 4).toBitVec == 3#2) = false := by
      simpa using hmod3
    simp [x86_decode_sib_p, hrm, this]
  have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
    hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have hrun := lea_mem_run hm (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2 hmod3 hea
  rw [← hl, hreg, regIdx_r] at hrun
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [← hpc]) hC.1

theorem instrSim_lea64 : InstrSimFor Enc.enc Lea64 :=
  instrSim_or instrSim_lea64BD instrSim_lea64BI

end KrakenRefinement.Sim.MemAlu
