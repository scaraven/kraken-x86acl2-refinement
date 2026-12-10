import KrakenRefinement.Sim.Forms.Bts.Forms16
import KrakenRefinement.Model.Forms.Bt.Exec16

/-!
# Stage T3: `bt r16, r16` and `bt r16, imm8`

`BtRR16`: a 16-bit register base and offset (`66 [REX] 0F A3 /r`, the offset in ModRM `reg`);
`BtRI16`: an imm8 offset (`66 [REX] 0F BA /4 ib`). Every base and offset register, every imm8
the encoder admits (`inSU 8`), every address-size tag. Kraken (`Sem:955-959`, `BitOffset.interp`)
sets CF to bit `offset mod 16` of the low word of the base, keeps ZF, and leaves PF AF SF OF
undefined (∀); the model (`bt16_a3_exec_run`, `bt16_ba_exec_run`) writes CF the same and draws
PF AF SF OF, which the simulated Kraken outcome takes. No register is written. The decode is
S3's `decode_66_two`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Bt
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Bts

namespace KrakenRefinement.Sim.Bt

section Kraken
variable [Host] (k : Nat) (aw : Width) (b r : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem btRR16_instrEffect :
    (instrEffect k (.regular aw .W16 (.bt (.low b .W16) (.reg (.low r .W16)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with status := { st with
        cf := (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 16).toNat % 16),
        zf := dat.status.zf } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : (dat.regs.get (.low b .W16)).getLsbD ((dat.regs.get (.low r .W16)).toNat % 16) =
      (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 16).toNat % 16) := by
    rw [Rot816.get_low16, Rot816.get_low16, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf]
  exact Iff.rfl

theorem btRI16_instrEffect :
    (instrEffect k (.regular aw .W16 (.bt (.low b .W16) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with status := { st with
        cf := (dat.regs.get64 b).getLsbD (immBit k e 16), zf := dat.status.zf } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : (dat.regs.get (.low b .W16)).getLsbD (immBit k e 16) =
      (dat.regs.get64 b).getLsbD (immBit k e 16) := by
    rw [Rot816.get_low16, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf]
  exact Iff.rfl

end Kraken

/-- `bt r16, r16`. -/
def BtRR16 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W16 (.bt (.low b .W16) (.reg (.low r .W16)))

/-- `bt r16, imm8`. -/
def BtRI16 (i : Instr) : Prop := ∃ aw b e, i = .regular aw .W16 (.bt (.low b .W16) (.imm e))

section Dispatch
variable [SailChoice]

theorem dispatch16_bt_a3 {pm sr tr n mp rex modrm sib} (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pf66 0x0F#8 n) mp rex 0xA3#8 modrm sib).run σ =
      (x86_bt_0f_a3 pm sr tr (pf66 0x0F#8 n) rex 0xA3#8 modrm sib).run σ := by
  rw [dispatch_A3, pf66_lck]; simp

theorem dispatch16_bt_ba {pm sr tr n mp rex modrm sib} (hreg : _get_modr_m_reg modrm = 4#3)
    (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pf66 0x0F#8 n) mp rex 0xBA#8 modrm sib).run σ =
      (x86_bt_bts_btr_btc_0f_ba pm sr tr (pf66 0x0F#8 n) rex 0xBA#8 modrm sib).run σ := by
  rw [dispatch_BA4 (pf66_lck _ _) hreg]

end Dispatch

theorem instrSim_btRR16 : InstrSimFor Enc.enc BtRR16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, b, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := [0x66]) (W := false) (opc := [0x0f, 0xa3])
    (rc := Enc.regCode (.low r .W16)) (r := Reg.low b .W16)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.btOp, Enc.opsz]; rfl) hbs
  change bs = [0x66] ++ rx ++ [0x0f, 0xa3] ++ [Enc.modrm 3 (Enc.regNum r) (Enc.regNum b)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [btRR16_instrEffect, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum r) (Enc.regNum b) (by decide)
  have hl' : bs.length = rx.length + 4 := by
    rw [hbs']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  obtain ⟨pn, hfde⟩ := decode_66_two (op := 0xa3) (mb := Enc.modrm 3 (Enc.regNum r) (Enc.regNum b))
    hm hrip hrx ⟨[], by rw [hbs']; simp⟩ hbytes
    (fun j hj => hcan j (by omega)) hmd3 (fun pn => by revert pn; decide) (by decide)
  have hbi := regIdx_bit (k := 0#2) b hB
  have hri := regIdx_bit (k := 2#2) r hRb
  obtain ⟨p, a, sg, o, cs, hexec⟩ := bt16_a3_exec_run (sib := 0#8) hm (rx.length + 4) (by omega)
    (fun j hj => hcan j (by omega)) (pf66_adr _ _) (pf66_seg _ _) (pf66_opr _ _) hW hmd3 hf
    (by rw [hrm, hbi.1]; exact hR.regs.1 b) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun := hfde.trans ((dispatch16_bt_a3 σ).trans hexec)
  simp only [btPost, btFlags_eq] at hrun
  rw [hfz, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o, ← hl'] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_flags_rip hR hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc])
    hC.1

theorem instrSim_btRI16 : InstrSimFor Enc.enc BtRI16 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr_imm8 (pre := [0x66]) (W := false) (opc := [0x0f, 0xba])
    (rc := Enc.digit 4) (r := Reg.low b .W16) (e := e)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.btOp, Enc.opsz]; rfl) hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hbs'
  change bs = [0x66] ++ rx ++ [0x0f, 0xba] ++ [Enc.modrm 3 4 (Enc.regNum b)] ++ Enc.leBytes v 1
    at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, -, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [btRI16_instrEffect, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 4 (Enc.regNum b) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 := ⟨_, rfl⟩
  have hl' : bs.length = M + 1 := by rw [hbs']; simp [Enc.leBytes]; omega
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 M)]? =
      some (BitVec.ofInt 8 v) := by
    have := hbytes M (by omega)
    rw [this, ← leBytes_one]
    congr 2
    simp [hbs', hM, Enc.leBytes]
  obtain ⟨pn, hfde⟩ := decode_66_two (op := 0xba) (mb := Enc.modrm 3 4 (Enc.regNum b)) hm hrip
    hrx ⟨Enc.leBytes v 1, by rw [hbs']; simp⟩ hbytes
    (fun j hj => hcan j (by omega)) hmd3 (fun pn => by revert pn; decide) (by decide)
  rw [← hM] at hfde
  have hbi := regIdx_bit (k := 0#2) b hB
  have hreg4 : _get_modr_m_reg (Enc.modrm 3 4 (Enc.regNum b)).toBitVec = 4#3 := hreg
  obtain ⟨p, a, sg, o, cs, hexec⟩ := bt16_ba_exec_run (sib := 0#8) hm hrip M (by omega)
    (fun j hj => hcan j (by omega)) (pf66_adr _ _) (pf66_seg _ _) (pf66_opr _ _) hW hmd3 hreg4
    hib hf (by rw [hrm, hbi.1]; exact hR.regs.1 b)
  have hrun := hfde.trans ((dispatch16_bt_ba hreg4 σ).trans hexec)
  have hbit : (BitVec.ofInt 8 v).toNat % 16 = immBit k e 16 := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt, hlen]
    rfl
  simp only [btPost, btFlags_eq, hbit] at hrun
  rw [hfz, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o, ← hl'] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_flags_rip hR hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc])
    hC.1

end KrakenRefinement.Sim.Bt
