import KrakenRefinement.Sim.Forms.NarrowMov.Cmov
import KrakenRefinement.Sim.Forms.NarrowMovx.Mem
import KrakenRefinement.Model.Forms.NarrowMov.CmovMem

/-!
# Stage T3: `cmovcc r16, word [m]`

`Cmov16M`: `cmovcc d, word [m]`, `d` any 16-bit register, every condition, any operand at address
size 64 (`enc_gshape`, `operand_any`). The encoder emits `66 [REX] 0F 40+cc /r`. Kraken loads the
word whatever the condition (faulting outside its data memory) and writes
`if cc then v else d` into the low word of `d`; the model (`ncmov16m_exec_run`) reads the same
two bytes and writes the low word when the condition holds, nothing otherwise. The decode is S1's
`decode_mem` with the prefix `66`. No flag is written.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.AluReg
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.AluReg KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.BitCount

namespace KrakenRefinement.Sim.NarrowMov

/-- `cmovcc d, word [m]` (address size 64). -/
def Cmov16M (i : Instr) : Prop :=
  ∃ (cc : CondCode) (d : Reg .W16) (mA : AddrExpr), i = .regular .W64 .W16 (.cmovcc cc d (.mem mA))

theorem cmov16M_instrEffect [Host] (k : Nat) (cc : CondCode) (d : Reg .W16) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W16 (.cmovcc cc d (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d' => .done ⟨{ d' with regs := (d'.regs.set d
          (if cc.interp d'.status then v else d'.regs.get d)) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem cmov66_mp (cc : CondCode) (n : BitVec 4) :
    compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit
        (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec (pfAll [0x66] n) =
      compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit
        (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec (pfAll [0x66] 0) ∧
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit
        (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec (pfAll [0x66] 0))
      (UInt8.ofNat (0x40 + Enc.ccNum cc)).toBitVec = true := by
  revert n; cases cc <;> decide

theorem ld_val16 (x : Int) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (BitVec.ofInt (8 * 2) x)
      256) 512) 64).setWidth 16 = BitVec.ofInt 16 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

variable [SailChoice]

omit [SailChoice] in
theorem instrSim_cmov16M : InstrSimFor Enc.enc Cmov16M := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨cc, d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := [0x66]) (W := false)
    (opc := [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (rc := Enc.regCode d) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.opsz, Enc.rmMod]; rfl) hbs
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [cmov16M_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨o1, o2, o3, o4⟩ := cmov16_op cc
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_mem hm hrip (pre := [0x66]) (.inr (.inr (.inl rfl))) hrx
    ⟨t, by simpa using ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) _
    (fun n => ⟨(cmov66_mp cc n).1, (cmov66_mp cc n).2⟩) o4 (by simpa using hmbm)
    (by simpa using hsib) M (by simp; omega)
  obtain ⟨hseg, hadr, hlck, -, -, hopr⟩ := pfAll_fields (pre := [0x66]) (.inr (.inr (.inl rfl))) pn
  simp only [List.mem_singleton, ↓reduceIte] at hopr
  have hcd : NCorr .W16 d (reg_index (BitVec.ofNat 3 (Enc.regCode d).num) (rxv rx) 2#2)
      (rxv rx) :=
    ncorr_enc (.inr rfl) d (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hexec := ncmov16m_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) hadr hseg
    hopr hW o1 o2
    (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) hf
    (by rw [hreg]; exact hcd.write σ s.data.regs _ hlog (hR.regs.1 _))
    (by rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog)
  have hrun := hfde.trans ((dispatch_cmovcc_run' o1 o2 hlck σ).trans hexec)
  rw [o3, ccHolds_ccNum cc hR.flags hf, ← hl'] at hrun
  cases hcc : cc.interp s.data.status
  · simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hrun hQ hC
    rw [set_get_self16] at hQ hC
    exact sim_rip hR hrun hQ rfl (by simp [hlen, ← hpc]) hC.1
  · simp only [hcc, ↓reduceIte] at hrun hQ hC
    refine sim_gpr_rip hR d.base hrun hQ ?_ rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
    simp only
    rw [set_narrow (.inr rfl), rbAccN_ofBytes, ld_val16]

end KrakenRefinement.Sim.NarrowMov
