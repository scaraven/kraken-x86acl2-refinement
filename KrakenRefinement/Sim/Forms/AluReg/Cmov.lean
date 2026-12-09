import KrakenRefinement.Sim.Lib.Setcc
import KrakenRefinement.Model.Forms.AluReg.Cmov

/-!
# Batch B1 (`AluReg`): `cmovcc r64, r64` (`Cmov64`)

The encoder emits `REX.W 0F 40+cc /r` with mod = 11 (destination in ModRM `reg`) under every
hint. Kraken writes `if cc then src else dst` into the destination (at 64 bits a no-op when the
condition fails); the model writes the destination only when the condition holds. The model's
condition on the encoded nibble is Kraken's `cc.interp` (`ccHolds_ccNum`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluReg

namespace KrakenRefinement.Sim.AluReg

/-- `cmovcc r64, r64`. -/
def Cmov64 (i : Instr) : Prop :=
  ∃ aw cc d r, i = .regular aw .W64 (.cmovcc cc (.low d .W64) (.reg (.low r .W64)))

/-! ## Encoder side -/

theorem enc_cmov64 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width} {cc : CondCode}
    {d r : Reg64} {bs : List UInt8}
    (he : Enc.encode L a n h
      (.regular aw .W64 (.cmovcc cc (.low d .W64) (.reg (.low r .W64)))) = some bs) :
    bs = [rexRB d r, 0x0F, (0x40 + UInt8.ofNat (Enc.ccNum cc)),
      Enc.modrm 3 (Enc.regNum d) (Enc.regNum r)] := by
  simp only [Enc.encode, Enc.encodeAt, Enc.operationForms, Enc.rmMod, Enc.withModRM,
    Enc.regCode, Enc.regMod, Enc.opsz, Enc.lits] at he
  have e1 : ∀ x : Reg64, @decide (8 ≤ Enc.regNum x) (Nat.decLe 8 (Enc.regCode (Reg.low x .W64)).num)
      = decide (8 ≤ Enc.regNum x) := fun _ => rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_or, e1, rex_eq] at he
  simp [Enc.firstFit, Enc.resolve] at he
  exact he.2.symm

theorem cmov_opcode (cc : CondCode) :
    0x40 ≤ ((0x40 + UInt8.ofNat (Enc.ccNum cc))).toBitVec.toNat ∧
    ((0x40 + UInt8.ofNat (Enc.ccNum cc))).toBitVec.toNat ≤ 0x4F ∧
    ((0x40 + UInt8.ofNat (Enc.ccNum cc))).toBitVec.setWidth 4 = BitVec.ofNat 4 (Enc.ccNum cc) := by
  cases cc <;> decide

/-! ## Kraken side -/

theorem cmov64_instrEffect [Host] (k : Nat) (aw : Width) (cc : CondCode) (d r : Reg64)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W64 (.cmovcc cc (.low d .W64) (.reg (.low r .W64)))) dat).All P ↔
    P ⟨{ dat with
          regs := dat.regs.set64 d
            (if cc.interp dat.status then dat.regs.get64 r else dat.regs.get64 d) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem set64_get64_self (m : Reg64s) (r : Reg64) : m.set64 r (m.get64 r) = m := by
  cases r <;> rfl

/-! ## The obligation -/

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing only `rip`, when Kraken's successor changes only the pc. -/
theorem sim_rip (hR : R E hints s σ) {pc : BitVec 64}
    (hrun : (x86_fetch_decode_execute ()).run σ = .ok () { σ with regs := σ.regs.insert .rip pc })
    (hQ : Q s') (hd : s'.data = s.data) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun _ => by rw [hd]⟩
  · refine R.of_regs hR (RegsAgree.keep hR.regs (by rw [hd]) (by rw [hd]) (fun q => ?_) ?_)
      (FlagsAgree.keep hR.flags (by rw [hd]) (by rw [hd]) ?_) ⟨?_, hcan⟩ (by rw [hd]) rfl ?_
    · simp only [gprGet?_insert_rip]
    · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip hR.mode _ rfl
  · exact frame_of_regs rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end Post

theorem instrSim_cmov64 : InstrSimFor Enc.enc Cmov64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, cc, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := enc_cmov64 (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (n := (ctxAt Enc.enc hints k).size) (h := hints k) (aw := aw) (cc := cc) (d := d) (r := r) hbs
  rw [cmov64_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hcond := ccHolds_ccNum cc hR.flags hf
  obtain ⟨o1, o2, o3⟩ := cmov_opcode cc
  subst hbs'
  obtain ⟨hr1, hr2, hmod, hrm, hdg⟩ := add_decode d r
  have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
  have h2 := hbytes 2 (by simp); have h3 := hbytes 3 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2 h3
  rw [show UInt8.toBitVec 0x0F = 0x0F#8 from rfl] at h1
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 4 =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [toBitVec_add_ofNat, hpc, ← hlen]; rfl
  have hstep := cmov_exec_run hm hrip 2 (by decide) hcan 1#4 h2 h3 o1 o2 hmod
    (rexw_facts _ hr1 hr2) (by rw [hrm]; exact hR.regs.1 r) hf
  rw [o3, hcond, hdg, show 2 + 2 = 4 from rfl, hnext] at hstep
  have hrun := (fde_rex_plain_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1
    (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((congrArg (EStateM.run · σ) (dispatch_0F _ _ _ _ _ _ _)).trans hstep)
  cases hcc : cc.interp s.data.status
  · simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hrun hQ hC
    rw [set64_get64_self] at hQ hC
    exact sim_rip hR hrun hQ rfl rfl hC.1
  · simp only [hcc, ↓reduceIte] at hrun hQ hC
    exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl rfl hC.1

end KrakenRefinement.Sim.AluReg
