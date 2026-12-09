import KrakenRefinement.Sim.Forms.Reg32.Cmov
import KrakenRefinement.Sim.Forms.MemSrc.Movx

/-!
# Stage S5 (`MemSrc`): `cmovcc r64, [m]` and `cmovcc r32, [m]`

`[REX] 0F 40+cc /r` with the source `[b + e]` or `[b + x*s + e]` (address size 64), REX.W for
the 64-bit form, for every condition, destination, base, index, displacement and hint. Kraken
(`Sem:640-644`) loads the source first, whatever the condition, then writes
`if cc then src else dst` (at 32 bits zero-extended, so a false condition still clears the upper
half); the model's `x86_cmovcc` reads the operand first too (`cmov64_exec_run'`,
`cmov32_exec_run'`). A load Kraken cannot do is `False` under `Effects.All`, so the proofs cover
exactly the runs whose source is readable; the hardware vectors `f-cmov*` (`test/hw/s5/`) show
the CPU faulting on an unreadable source with the condition false.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.AluReg KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AluReg

namespace KrakenRefinement.Sim.MemSrc

/-- `cmovcc r64, qword [b + ix + e]`. -/
def CmovM64 (i : Instr) : Prop :=
  ∃ cc d b ix e, i = .regular .W64 .W64 (.cmovcc cc (.low d .W64)
    (.mem ⟨some (.reg b), ix, e⟩))

/-- `cmovcc r32, dword [b + ix + e]`. -/
def CmovM32 (i : Instr) : Prop :=
  ∃ cc d b ix e, i = .regular .W64 .W32 (.cmovcc cc (.low d .W32)
    (.mem ⟨some (.reg b), ix, e⟩))

section Kraken
variable [Host] (k : Nat) (cc : CondCode) (d b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem cmovM64_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.cmovcc cc (.low d .W64)
        (.mem ⟨some (.reg b), ix, e⟩))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => .done ⟨{ d' with regs := (d'.regs.set64 d
          (if cc.interp d'.status then v else d'.regs.get (.low d .W64))) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem cmovM32_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.cmovcc cc (.low d .W32)
        (.mem ⟨some (.reg b), ix, e⟩))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun v d' => .done ⟨{ d' with regs := (d'.regs.set64 d
          ((if cc.interp d'.status then v else d'.regs.get (.low d .W32)).zeroExtend 64)) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

theorem zx_mem64_self (x : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend x 256) 512) 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

theorem zx_mem32_self (x : BitVec 32) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend x 256) 512)
      64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

theorem instrSim_cmovM64 : InstrSimFor Enc.enc CmovM64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨cc, d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := []) (W := true)
    (opc := [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([] ++ rx ++ [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (Enc.regNum d) b ix e
    T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [cmovM64_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  rw [← hlen, get_low64] at hstep
  rw [← hlen] at hl1
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hcond := ccHolds_ccNum cc hR.flags hf
  have hop : UInt8.ofNat (0x40 + Enc.ccNum cc) = 0x40 + UInt8.ofNat (Enc.ccNum cc) := by
    cases cc <;> rfl
  obtain ⟨o1, o2, o3⟩ := cmov_opcode cc
  rw [← hop] at o1 o2 o3
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => (cmov_op_facts o1 o2 pn).1)
    (cmov_op_facts o1 o2 0).2.2.2.2.2 hmbm hsib M (by simp; omega)
  have hrun := cmov64_exec_run' hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) hW o1 o2
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) hf
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, o3, hcond, zx_mem64_self, rbAcc8_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_cmovcc_run o1 o2 σ).trans hrun)
  rw [← hl'] at hrun'
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat bs.length).toBitVec := by
    rw [toBitVec_add_ofNat, hpc]
  rw [hnext] at hrun'
  cases hcc : cc.interp s.data.status
  · simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hrun' hQ hC
    rw [set64_get64_self] at hQ hC
    exact sim_rip hR hrun' hQ rfl rfl hC.1
  · simp only [hcc, ↓reduceIte] at hrun' hQ hC
    exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl rfl hC.1

theorem instrSim_cmovM32 : InstrSimFor Enc.enc CmovM32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨cc, d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := []) (W := false)
    (opc := [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([] ++ rx ++ [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (Enc.regNum d) b ix e
    T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [cmovM32_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  rw [← hlen, get_low32] at hstep
  rw [← hlen] at hl1
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hcond := ccHolds_ccNum cc hR.flags hf
  have hop : UInt8.ofNat (0x40 + Enc.ccNum cc) = 0x40 + UInt8.ofNat (Enc.ccNum cc) := by
    cases cc <;> rfl
  obtain ⟨o1, o2, o3⟩ := cmov_opcode cc
  rw [← hop] at o1 o2 o3
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => (cmov_op_facts o1 o2 pn).1)
    (cmov_op_facts o1 o2 0).2.2.2.2.2 hmbm hsib M (by simp; omega)
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  have hrun := cmov32_exec_run' hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW o1 o2
    (fun seg hs => operand_mem_run hm 4 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _))
    (by rw [hreg, hrd]; exact hR.regs.1 d) hf
  rw [hreg, hrd, o3, hcond, zx_mem32_self, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_cmovcc_run o1 o2 σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.MemSrc
