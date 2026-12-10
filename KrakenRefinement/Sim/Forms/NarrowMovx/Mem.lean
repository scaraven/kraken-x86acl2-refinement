import KrakenRefinement.Sim.Forms.NarrowMovx.Forms
import KrakenRefinement.Sim.Forms.BitCount.MemDecode
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage T3 (`NarrowMovx`): `movzx r16, byte [m]` and `movsx r16, byte [m]`

`Movzx8M16`, `Movsx8M16`: `66 [REX] 0F B6 /r`, `66 [REX] 0F BE /r` with a memory source at
address size 64, any operand (`enc_gshape`, `operand_any`: base register, index and scale,
rip-relative, or absolute), destination any 16-bit register. Kraken loads one byte (faulting
outside its data memory) and replaces the low word of the destination with it zero- or
sign-extended to 16 bits; the model's handlers at operand size 2 (`movzx16_exec_run`,
`movsx16_exec_run`) read the same byte (`rme_size1_run`) and write the same word through
`write_rgfi_size 2` (`NCorr.write`), keeping bits 16..63. The decode is S1's `decode_mem` with
the prefix `66`. No flag is read or written.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.MemSrc KrakenRefinement.Model.NarrowMovx
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.AddrAny
open KrakenRefinement.Sim.BitCount

namespace KrakenRefinement.Sim.NarrowMovx

/-- `movzx r16, byte [m]` (address size 64). -/
def Movzx8M16 (i : Instr) : Prop :=
  ∃ (d : Reg .W16) (mA : AddrExpr), i = .regular .W64 .W16 (.movzx (.reg d) (.mem mA : RegOrMem .W8))

/-- `movsx r16, byte [m]` (address size 64). -/
def Movsx8M16 (i : Instr) : Prop :=
  ∃ (d : Reg .W16) (mA : AddrExpr), i = .regular .W64 .W16 (.movsx (.reg d) (.mem mA : RegOrMem .W8))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem movzx8M16_instrEffect (d : Reg .W16) (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W16 (.movzx (.reg d) (.mem mA : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set d (v.zeroExtend 16) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem movsx8M16_instrEffect (d : Reg .W16) (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W16 (.movsx (.reg d) (.mem mA : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set d (v.signExtend 16) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Values -/

theorem zx_mem16 (x : Int) :
    (Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (BitVec.ofInt (8 * 1) x)
      256) 512) 64).setWidth 16 = (BitVec.ofInt 8 x).zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

theorem sx_mem16 (x : Int) :
    (((Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend
      (BitVec.ofInt (8 * 1) x) 256) 512) 8).signExtend 16).setWidth 64).setWidth 16 =
      (BitVec.ofInt 8 x).signExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend, BitVec.getLsbD_signExtend]

/-! ## Decode -/

theorem movx66_mp (op : UInt8) (hop : op = 0xb6 ∨ op = 0xbe) (n : BitVec 4) :
    compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec (pfAll [0x66] n) =
      compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec (pfAll [0x66] 0) ∧
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec (pfAll [0x66] 0))
      op.toBitVec = true := by
  rcases hop with rfl | rfl <;> revert n <;> decide

/-! ## The forms -/

variable [SailChoice]

omit [SailChoice] in
/-- `movzx r16, byte [m]` and `movsx r16, byte [m]`: the shared part of the two simulations. -/
theorem instrSim_movx8M16 (sign : Bool) :
    InstrSimFor Enc.enc (fun i => ∃ (d : Reg .W16) (mA : AddrExpr),
      i = .regular .W64 .W16 (if sign then .movsx (.reg d) (.mem mA : RegOrMem .W8)
        else .movzx (.reg d) (.mem mA : RegOrMem .W8))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := [0x66]) (W := false)
    (opc := [0x0f, if sign then 0xbe else 0xb6]) (rc := Enc.regCode d) (tl := [])
    (by cases sign <;>
      simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod] <;> rfl) hbs
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  have hop : (if sign then (0xbe : UInt8) else 0xb6) = 0xb6 ∨
      (if sign then (0xbe : UInt8) else 0xb6) = 0xbe := by cases sign <;> simp
  obtain ⟨pn, hfde⟩ := decode_mem hm hrip (pre := [0x66]) (.inr (.inr (.inl rfl))) hrx
    ⟨t, by simpa using ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) _
    (fun n => ⟨(movx66_mp _ hop n).1, (movx66_mp _ hop n).2⟩)
    (by cases sign <;> decide) (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  obtain ⟨hseg, hadr, hlck, -, -, hopr⟩ := pfAll_fields (pre := [0x66]) (.inr (.inr (.inl rfl))) pn
  simp only [List.mem_singleton, ↓reduceIte] at hopr
  have hcd : NCorr .W16 d (reg_index (BitVec.ofNat 3 (Enc.regCode d).num) (rxv rx) 2#2)
      (rxv rx) :=
    ncorr_enc (.inr rfl) d (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hRb)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  have hlogR : ∀ V, (gprSet σ.regs d.base V).get? .log_register_writes = some false := fun V => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    rw [movzx8M16_instrEffect] at hstep
    obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
    rw [← hlen] at hl1 hstep
    obtain ⟨hQ, hC⟩ := hstep
    obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
    have hm0 := hmb 0 (by decide)
    simp only [BitVec.add_zero] at hm0
    have hrun := movzx16_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) hadr hseg
      hopr hW
      (fun seg hs => operand_mem_run hm 1 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
        (rme_size1_run hm hrip
          (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
              exact this)
          (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
      (by rw [hreg]; exact hcd.write σ s.data.regs _ hlog (hR.regs.1 _)) (hlogR _)
    have hrun' := hfde.trans ((dispatch_B6_run hlck σ).trans hrun)
    rw [← hl'] at hrun'
    refine sim_gpr_rip hR d.base hrun' hQ ?_ rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
    simp only
    rw [set_narrow (w := .W16) (.inr rfl), rbAccN_ofBytes, zx_mem16]
  · simp only [↓reduceIte] at hstep
    rw [movsx8M16_instrEffect] at hstep
    obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
    rw [← hlen] at hl1 hstep
    obtain ⟨hQ, hC⟩ := hstep
    obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
    have hm0 := hmb 0 (by decide)
    simp only [BitVec.add_zero] at hm0
    have hrun := movsx16_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) hadr hseg
      hopr hW
      (fun seg hs => operand_mem_run hm 1 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
        (rme_size1_run hm hrip
          (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
              exact this)
          (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
      (by rw [hreg]; exact hcd.write σ s.data.regs _ hlog (hR.regs.1 _)) (hlogR _)
    have hrun' := hfde.trans ((dispatch_BE_run hlck σ).trans hrun)
    rw [← hl'] at hrun'
    refine sim_gpr_rip hR d.base hrun' hQ ?_ rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
    simp only
    rw [set_narrow (w := .W16) (.inr rfl), rbAccN_ofBytes, sx_mem16]

omit [SailChoice] in
theorem instrSim_movzx8M16 : InstrSimFor Enc.enc Movzx8M16 := by
  intro _ _ hints k i s σ Q hk ⟨d, mA, hi⟩ hp hpc he hR hstep
  exact instrSim_movx8M16 false hints k i s σ Q hk ⟨d, mA, by simp [hi]⟩ hp hpc he hR hstep

omit [SailChoice] in
theorem instrSim_movsx8M16 : InstrSimFor Enc.enc Movsx8M16 := by
  intro _ _ hints k i s σ Q hk ⟨d, mA, hi⟩ hp hpc he hR hstep
  exact instrSim_movx8M16 true hints k i s σ Q hk ⟨d, mA, by simp [hi]⟩ hp hpc he hR hstep

end KrakenRefinement.Sim.NarrowMovx
