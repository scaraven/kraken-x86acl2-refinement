import KrakenRefinement.Sim.Forms.MemAlu.XorMR

/-!
# B3 `MemAlu`: `xor r64, [b + e]` and `xor r64, [b + x*s + e]` (`XorRM64`)

`REX.W 33 /r` with a memory source: base+disp (`MemShape`, `memOperand`) or base+index
(`MemShapeIdx`, `memOperandIdx`). Kraken reads the register, loads 8 bytes, xors, sets the status
with AF undefined and writes the register. The model's G-E handler (`alu_ge_mem_run`) reads the
same two values, writes the register, then rflags with AF from the choice source.
`logic_gpr_finish` is the common tail after the model run is reduced to `write_user_rflags
(logicFlags v f) afMask; write_iptr` on a state with GPR `d` set to `v`: it holds for every logic
result `v`, so it serves any logic operation with a register destination.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.MemAlu

namespace KrakenRefinement.Sim.MemAlu

/-- `xor r64, [b + e]`, address size 64. -/
def XorRM64BD (i : Instr) : Prop :=
  ∃ d b e, i = .regular .W64 .W64 (.xor (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), none, e⟩)))

/-- `xor r64, [b + x*s + e]`, address size 64. -/
def XorRM64BI (i : Instr) : Prop :=
  ∃ d b x s e, i = .regular .W64 .W64 (.xor (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)))

/-- `xor r64, m` with `m` base+disp or base+index (the plan's `XorRM64`). -/
def XorRM64 (i : Instr) : Prop := XorRM64BD i ∨ XorRM64BI i

/-! ## Kraken side -/

theorem xorRM_instrEffect [Host] (k : Nat) (d : Reg64) (m : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.xor (.reg (.low d .W64)) (.regOrMem (.mem m)))) dat).All
        P ↔
    (dat.load ((@AddrExpr.interp _ ⟨.W64⟩ m dat.regs
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩).zeroExtend 64) .W64
      (fun v d' => undefined fun af : Bool =>
        .done ⟨{ d' with
            status := .from_result (dat.regs.get (.low d .W64) ^^^ v)
              { cf := false, of := false, af }
            regs := d'.regs.set (.low d .W64) (dat.regs.get (.low d .W64) ^^^ v) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

/-! ## The common tail -/

section Finish
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- A logic operation with result `v` written to GPR `d`: from the model run reduced to its
flag/rip tail and Kraken's outcome for every AF, the conclusion of `InstrSimFor`. -/
theorem logic_gpr_finish (hR : R E hints s σ) (d : Reg64) {v pc : BitVec 64} {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) (hcpc : Canonical pc)
    (hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags v f) afMask
          write_iptr .Mode_64bit (pc.setWidth 48)).run { σ with regs := gprSet σ.regs d v })
    (st : Bool → MachineState) (hstep : ∀ af, Q (st af) ∧ CanonSucc (st af))
    (hregs : ∀ af, (st af).data.regs = s.data.regs.set64 d v)
    (hz : ∀ af, (st af).data.zmms = s.data.zmms)
    (hs : ∀ af, (st af).data.status = .from_result v { cf := false, of := false, af })
    (hdf : ∀ af, (st af).data.df = s.data.df) (hdmem : ∀ af, (st af).data.dmem = s.data.dmem)
    (hpc : ∀ af, pc = (st af).pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  have hfl : (gprSet σ.regs d v).get? .rflags = some f := by rw [rflags_gprSet]; exact hf
  have hlog1 : (gprSet σ.regs d v).get? .log_register_writes = some false := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hlog
  have hrun : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := ((gprSet σ.regs d v).insert .rflags
          (rflagsMergeAF f (logicFlags v f) (undefBit σ))).insert .rip pc
        choiceState := undefNext σ } := by
    rw [hpre, run_bind, write_user_rflags_af_run _ hfl]
    exact write_iptr_run hcpc (by rw [get?_insert_ne (by decide)]; exact hlog1)
  rw [rflagsMergeAF_logicFlags, ← bool_to_bits_getLsbD (undefBit σ)] at hrun
  obtain ⟨hQ, hC⟩ := hstep ((undefBit σ).getLsbD 0)
  exact sim_gpr_flags_rip hR d hf false _ _ _ _ false _ hrun hQ (hregs _) (hz _)
    ((hs _).trans (status_from_result _ _)) (hdf _) (hdmem _) (hpc _) hC.1

end Finish

/-! ## The obligations -/

theorem instrSim_xorRM64BD : InstrSimFor Enc.enc XorRM64BD := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨-, hshape⟩ := enc_xor_rm (h := hints k) hbs
  rw [xorRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  change Mem.loadBytes _ (krAddr _ b e _) 8 = some bs8 at hl8
  rw [krAddr_eq, ← hlen] at hl8
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShape_prefix hshape)
  obtain ⟨hr1, hr2⟩ := rex_bounds d b
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, n, hmd, hn, hb2, hmod3, hcase⟩ :=
    memOperand hm hrip hshape hbytes hcan (hR.regs.1 b)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec) (rexRB d b).toBitVec 2#2)) = some A := by
    rw [modrm_reg md hmd d b]; exact hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    rw [hv]; simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x33#8 := hb1
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A ^^^ B) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (A ^^^ B) } := by
    rcases hcase with ⟨h4, hl, hea⟩ | ⟨h4, hl, hb3, hea⟩
    · obtain ⟨hrm4, -, -⟩ := modrm_rm md hmd d b h4
      have hns : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false =
          false := by simp [x86_decode_sib_p, hrm4]
      have hdec := fde_rex_modrm_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hns
      have := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
        hmod3 (by decide) 5 (dispatch_33_sib · · _ _ _) hea (fun j hj => hcw j hj) _
        (fun j hj => hmb j hj) hf hdst hspec
      rw [← hl, modrm_reg md hmd d b] at this
      exact this
    · obtain ⟨hrm, -, -, -, -⟩ := modrm_sib md hmd d b h4
      have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec false =
          true := by
        have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) (rmOf b)).toBitVec == 3#2) =
            false := by simpa using hmod3
        simp [x86_decode_sib_p, hrm, this]
      have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
        hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
      have := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
        hmod3 (by decide) 5 (dispatch_33_sib · · _ _ _) hea (fun j hj => hcw j hj) _
        (fun j hj => hmb j hj) hf hdst hspec
      rw [← hl, modrm_reg md hmd d b] at this
      exact this
  exact logic_gpr_finish hR d hf (hcan _ (Nat.le_refl _)) hpre _ hstep (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [hlen, ← hpc])

theorem instrSim_xorRM64BI : InstrSimFor Enc.enc XorRM64BI := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, x, sc, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, -, hshape⟩ := enc_xor_rm_idx (h := hints k) hbs
  rw [xorRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  change Mem.loadBytes _ (krAddrIdx _ b x sc e _) 8 = some bs8 at hl8
  rw [krAddrIdx_eq, ← hlen] at hl8
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hb0, hb1⟩ := prefix_bytes hbytes (memShapeIdx_prefix hshape)
  obtain ⟨hr1, hr2⟩ : 0x48 ≤ (rexRXB d x b).toBitVec.toNat ∧
      (rexRXB d x b).toBitVec.toNat ≤ 0x4F := rexB_bounds _ _ _
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, n, hmd, hn, hl, hb2, hb3, hmod3, hea⟩ :=
    memOperandIdx hm hrip hshape hx hbytes hcan (hR.regs.1 b) (hR.regs.1 x)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  obtain ⟨-, hreg, hrm⟩ := modrm4_fields md (Enc.regNum d)
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) 4).toBitVec) (rexRXB d x b).toBitVec 2#2)) = some A := by
    rw [hreg, regIdx_r]; exact hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    rw [hv]; simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  have hb1' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x33#8 := hb1
  have hs : x86_decode_sib_p (Enc.modrm md (Enc.regNum d) 4).toBitVec false = true := by
    have : (_get_modr_m_mod (Enc.modrm md (Enc.regNum d) 4).toBitVec == 3#2) = false := by
      simpa using hmod3
    simp [x86_decode_sib_p, hrm, this]
  have hdec := fde_rex_modrm_sib_run hm hrip (fun j hj => hcan j (by omega)) hb0 hb1' hb2
    hb3 (by omega) hr2 (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have hpre := alu_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hdec hr1 hr2
    hmod3 (by decide) 5 (dispatch_33_sib · · _ _ _) hea (fun j hj => hcw j hj) _
    (fun j hj => hmb j hj) hf hdst hspec
  rw [← hl, hreg, regIdx_r] at hpre
  exact logic_gpr_finish hR d hf (hcan _ (Nat.le_refl _)) hpre _ hstep (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [hlen, ← hpc])

theorem instrSim_xorRM64 : InstrSimFor Enc.enc XorRM64 :=
  instrSim_or instrSim_xorRM64BD instrSim_xorRM64BI

end KrakenRefinement.Sim.MemAlu
