import KrakenRefinement.Sim.Forms.NarrowMov.Lea16
import KrakenRefinement.Sim.Forms.AddrAny.MovStore
import KrakenRefinement.Sim.Lib.Setcc
import KrakenRefinement.Model.Forms.NarrowMov.SetccMem

/-!
# Stage T3: `setcc byte [m]`

`SetccM`: `setcc cc, byte [m]`, every condition, any operand at address size 64 (`enc_gshape`,
`operand_any`). The encoder emits `[REX] 0F 90+cc /0`. Kraken (`Sem:638`) stores the byte 1 when
the condition holds and 0 otherwise (faulting outside its data memory); the model
(`setcc_mem_exec_run`) stores the same byte at the same address. No register other than `rip` and
no flag is written. The decode is S1's `decode_mem` with no prefix.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow
open KrakenRefinement.Sim.AluReg KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.BitCount

namespace KrakenRefinement.Sim.NarrowMov

/-- `setcc cc, byte [m]` (address size 64). -/
def SetccM (i : Instr) : Prop :=
  ∃ (cc : CondCode) (mA : AddrExpr), i = .regular .W64 .W8 (.setcc cc (.mem mA))

theorem setccM_instrEffect [Host] (k : Nat) (cc : CondCode) (mA : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.setcc cc (.mem mA))) dat).All P ↔
    (dat.store (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W8) (BitVec.ofNat 8 (cc.interp dat.status).toNat) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem setcc_mp (cc : CondCode) (n : BitVec 4) :
    compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit
        (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec (pfAll [] n) =
      compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit
        (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec (pfAll [] 0) ∧
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit
        (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec (pfAll [] 0))
      (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec = true ∧
    ((UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec == 32#8 ||
      ((UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec == 33#8 ||
      ((UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec == 34#8 ||
      (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec == 35#8))) = false := by
  revert n; cases cc <;> decide

theorem instrSim_setccM : InstrSimFor Enc.enc SetccM := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨cc, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0x0f, UInt8.ofNat (0x90 + Enc.ccNum cc)]) (rc := Enc.digit 0) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.rmMod]; rfl) hbs
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [setccM_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store8_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨o1, o2, o3⟩ := setcc_opcode cc
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_mem hm hrip (pre := []) (.inl rfl) hrx
    ⟨t, by simpa using ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) _
    (fun n => ⟨(setcc_mp cc n).1, (setcc_mp cc n).2.1⟩) (setcc_mp cc 0).2.2 (by simpa using hmbm)
    (by simpa using hsib) M (by simp; omega)
  obtain ⟨hseg, hadr, hlck, -, -, -⟩ := pfAll_fields (pre := []) (.inl rfl) pn
  have hrun := setcc_mem_exec_run (mp := compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit
    (UInt8.ofNat (0x90 + Enc.ccNum cc)).toBitVec (pfAll [] 0)) hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg o1 o2 hmod3 (hea M 0#3 (by simp; omega) rfl)
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this) hf
  have hrun' := hfde.trans hrun
  rw [o3, ccHolds_ccNum cc hR.flags hf, byte_of_bool, ← hl'] at hrun'
  exact sim_storeN_rip (n := 1) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.NarrowMov
