import KrakenRefinement.Sim.Lib.AluRR32
import KrakenRefinement.Model.Forms.AluReg.Mov

/-!
# Batch B1 (`AluReg`): `mov` between two registers (`MovRR64`, `MovRR32`)

The encoder's `movOp` emits `89 /r` (source in ModRM `reg`), or `8B /r` under `swap`
(destination in `reg`), mod = 11; REX.W with REX.R/REX.B for 64 bits, and for 32 bits a REX byte
`40 | R | B` only when a register is r8d..r15d (`rex32`). Kraken writes the source (its low half,
zero-extended, at 32 bits) into the destination; no flag changes.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Sim.AluReg

/-- `mov r64, r64`. -/
def MovRR64 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))

/-- `mov r32, r32`. -/
def MovRR32 (i : Instr) : Prop :=
  ∃ aw d r, i = .regular aw .W32 (.mov (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))

/-! ## Encoder side -/

theorem enc_mov_rr64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {d r : Reg64}
    {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))) = some bs) :
    n = 3 ∧ bs = (if h.swap then [rexRB d r, 0x8B, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)]
      else [rexRB r d, 0x89, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits, Enc.byteOr, Bool.or_false, rex_eq] at he
  cases hs : h.swap <;> simp [hs, Enc.firstFit, Enc.resolve] at he ⊢ <;>
    exact ⟨he.1.symm, he.2.symm⟩

theorem enc_mov_rr32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {d r : Reg64} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W32 (.mov (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))) = some bs) :
    bs = (if h.swap then rex32 d r ++ [0x8B, Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)]
      else rex32 r d ++ [0x89, Enc.modrm 3 (Enc.regNum r) (Enc.regNum d)]) := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.movOp, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits, Enc.byteOr, Bool.or_false, rexOpt_eq] at he
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W32)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  simp only [e1] at he
  cases hs : h.swap
  · rcases rex32_cases r d with hx | hx <;>
    · simp only [rex32] at hx
      simp only [hs, hx, Bool.false_eq_true, ↓reduceIte] at he ⊢
      simp [Enc.firstFit, Enc.resolve] at he ⊢
      exact he.2.symm
  · rcases rex32_cases d r with hx | hx <;>
    · simp only [rex32] at hx
      simp only [hs, hx, ↓reduceIte] at he ⊢
      simp [Enc.firstFit, Enc.resolve] at he ⊢
      exact he.2.symm

/-! ## Kraken side -/

theorem mov64_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64)))))
        dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (dat.regs.get64 r) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem mov32_instrEffect [Host] (k : Nat) (aw : Width) (d r : Reg64) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W32 (.mov (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32)))))
        dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d ((dat.regs.get (.low r .W32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

/-! ## `mov r64, r64` -/

theorem instrSim_movRR64 : InstrSimFor Enc.enc MovRR64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hbs'⟩ := enc_mov_rr64 (h := hints k) hbs
  rw [mov64_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hsize : Host.layout.instrSize k = 3 := by
    rw [← hlen, hbs']; split <;> rfl
  have hc : ∀ j ≤ 3, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := fun j hj =>
    hcan j (by rw [hlen, hsize]; exact hj)
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 r = B at hQ hC hB
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (gprSet σ.regs d B).insert .rip (s.pc.toBitVec + BitVec.ofNat 64 3) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      subst hbs'
      obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
      have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
      rw [show UInt8.toBitVec 137 = 0x89#8 from rfl] at h1
      rw [fde_rex_modrm_run hm hrip hc h0 h1 h2 (by omega) hr2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [x86_decode_sib_p, hmod]),
        mov_mr_rr8_exec_run hm 3 (by decide) hc 1#4 (rexw_facts _ hr1 hr2) hmod
          (by rw [hr]; exact hB), hd]
    · simp only [hsw, ↓reduceIte] at hbs'
      subst hbs'
      obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
      have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp); have h2 := hbytes 2 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
      rw [show UInt8.toBitVec 139 = 0x8B#8 from rfl] at h1
      rw [fde_rex_modrm_run hm hrip hc h0 h1 h2 (by omega) hr2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [x86_decode_sib_p, hmod]),
        mov_rm_rr8_exec_run hm 3 (by decide) hc 1#4 (rexw_facts _ hr1 hr2) hmod
          (by rw [hrm]; exact hB), hdg]
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hsize, ← hpc]) hC.1

/-! ## `mov r32, r32` -/

theorem instrSim_movRR32 : InstrSimFor Enc.enc MovRR32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_mov_rr32 (h := hints k) hbs
  rw [mov32_instrEffect, get_low32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 r = B at hQ hC hB
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs d ((B.setWidth 32).setWidth 64)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length) } := by
    cases hsw : (hints k).swap
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hbs'
      obtain ⟨hL, hmod, rx, pn, hw, hy, hx, hfde⟩ := alu32_fetch hm hrip hbs' hbytes hcan
        (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hfde]
      rw [show (UInt8.toBitVec 0x89) = 0x89#8 from rfl,
        mov_mr_rr4_exec_run hm bs.length hL hcan pn hw hmod (by rw [hx]; exact hB), hy]
    · simp only [hsw, ↓reduceIte] at hbs'
      obtain ⟨hL, hmod, rx, pn, hw, hy, hx, hfde⟩ := alu32_fetch hm hrip hbs' hbytes hcan
        (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hfde]
      rw [show (UInt8.toBitVec 0x8B) = 0x8B#8 from rfl,
        mov_rm_rr4_exec_run hm bs.length hL hcan pn hw hmod (by rw [hy]; exact hB), hx]
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AluReg
