import KrakenRefinement.Sim.Forms.AddrAny.Movsx32A
import KrakenRefinement.Sim.Forms.AddrAny.MemSrc32A
import KrakenRefinement.Sim.Forms.AddrAny.AluCarry32A
import KrakenRefinement.Sim.Forms.AddrAny.Misc32A
import KrakenRefinement.Sim.Lib.AddrAny32

/-!
# Stage S7 (pass 4): the pass-1/3 address-size-32 forms with any operand

The forms of `Movsx32A.lean`, `MemSrc32A.lean`, `AluCarry32A.lean` and `Misc32A.lean` (`movsx`,
`movzx r64`, `cmov`, `imul`, `mul`, `adc`, `sbb`, `movsxd`, `jmp [m]`, `call [m]`), each `…A`
restated as `…AAny`: `[m]` any operand `mA : AddrExpr` with a base register or none (absolute
`[disp32]`, index-only `[x*s + disp32]`), at address size 32. Each proof is the base-register proof
of the source with three swaps: `enc_gshape32` for `enc_ashape_ix32`, `operand_any32` for `opAt_p4
(operand_ix …)` + `krAddrIx32_eq`, `gshape_split` for `cshape_split` (`Sim/Lib/AddrAny32.lean`). A
`rip` base is in no predicate here (the base is `Option Reg64`: eip-relative has no encoding,
`memMod .W32` refuses it); an `rsp` index satisfies the predicates and is covered only vacuously
through `Encodable`; Kraken's address is `krAddrAny32`, its own `AddrExpr.interp` at `.W32`,
zero-extended.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Model.AluImm KrakenRefinement.Model.MemAlu KrakenRefinement.Model.AddrAny
open KrakenRefinement.Model.MemIx KrakenRefinement.Model.AluCarry KrakenRefinement.Model.AluReg
open KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc KrakenRefinement.Model.Control
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.AluReg KrakenRefinement.Sim.Control KrakenRefinement.Sim.ExtMisc
open KrakenRefinement.Sim.Addr32 KrakenRefinement.Sim.MemIx KrakenRefinement.Sim.MemSrc
open KrakenRefinement.Sim.MemAlu KrakenRefinement.Sim.AluCarry KrakenRefinement.Sim.Unary2 Sail
open Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Sim.AddrAny

/-! ## From `Sim/Forms/AddrAny/Movsx32A.lean` -/

def Movsx8M64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.movsx (.reg (.low d .W64))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W8))

theorem movsx8M64AAny_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W64 (.movsx (.reg (.low d .W64))
        (.mem mA : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.signExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsx8M64AAny : InstrSimFor Enc.enc Movsx8M64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := true)
    (opc := [0x0f, 0xbe]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xbe]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsx8M64AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xbe) hrx ⟨t, by simp [ht]⟩ hbytes sN
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrun := movsx67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW 0xBE#8 (.inl rfl) 1 rfl
    (fun seg hs => operand_mem67_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec)
        (by have := hmb 0 (by decide); simp only [BitVec.add_zero] at this
            exact this) seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_mem8, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `movsx r64, word [m]` at address size 32. -/
def Movsx16M64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.movsx (.reg (.low d .W64))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W16))

theorem movsx16M64AAny_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W64 (.movsx (.reg (.low d .W64))
        (.mem mA : RegOrMem .W16))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.signExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsx16M64AAny : InstrSimFor Enc.enc Movsx16M64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := true)
    (opc := [0x0f, 0xbf]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xbf]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsx16M64AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xbf) hrx ⟨t, by simp [ht]⟩ hbytes sN
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrun := movsx67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW 0xBF#8 (.inr rfl) 2 rfl
    (fun seg hs => operand_mem67_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_mem16, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `movsx r32, byte [m]` at address size 32. -/
def Movsx8M32AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W32 (.movsx (.reg (.low d .W32))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W8))

theorem movsx8M32AAny_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W32 (.movsx (.reg (.low d .W32))
        (.mem mA : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.signExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsx8M32AAny : InstrSimFor Enc.enc Movsx8M32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := false)
    (opc := [0x0f, 0xbe]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xbe]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsx8M32AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xbe) hrx ⟨t, by simp [ht]⟩ hbytes sN
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrun := movsx67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW 0xBE#8 (.inl rfl) 1 rfl
    (fun seg hs => operand_mem67_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec)
        (by have := hmb 0 (by decide); simp only [BitVec.add_zero] at this
            exact this) seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_mem8_32, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `movsx r32, word [m]` at address size 32. -/
def Movsx16M32AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W32 (.movsx (.reg (.low d .W32))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W16))

theorem movsx16M32AAny_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W32 (.movsx (.reg (.low d .W32))
        (.mem mA : RegOrMem .W16))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.signExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsx16M32AAny : InstrSimFor Enc.enc Movsx16M32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := false)
    (opc := [0x0f, 0xbf]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xbf]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsx16M32AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xbf) hrx ⟨t, by simp [ht]⟩ hbytes sN
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrun := movsx67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW 0xBF#8 (.inr rfl) 2 rfl
    (fun seg hs => operand_mem67_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_mem16_32, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-! ## From `Sim/Forms/AddrAny/MemSrc32A.lean` -/

def Movzx8M64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.movzx (.reg (.low d .W64))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W8))

/-- `movzx r64, word [m]` at address size 32, `m` not rip-relative. -/
def Movzx16M64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.movzx (.reg (.low d .W64))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W16))

section Kraken
variable [Host] (k : Nat) (d : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem movzxM64AAny_instrEffect (m : Width) (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W64 (.movzx (.reg (.low d .W64))
        (.mem mA : RegOrMem m))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) m
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Values -/

/-! ## The forms -/

theorem instrSim_movzx8M64AAny : InstrSimFor Enc.enc Movzx8M64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := true)
    (opc := [0x0f, 0xb6]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xb6]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzxM64AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xb6) hrx ⟨t, by simp [ht]⟩
    hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := movzx64_67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) hW 0xB6#8 1 rfl
    (fun seg hs => operand_mem67_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, zx_mem64 (by decide), rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx16M64AAny : InstrSimFor Enc.enc Movzx16M64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := true)
    (opc := [0x0f, 0xb7]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xb7]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzxM64AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xb7) hrx ⟨t, by simp [ht]⟩
    hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrun := movzx64_67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) hW 0xB7#8 2 rfl
    (fun seg hs => operand_mem67_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, zx_mem64 (by decide), rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `cmovcc r64, qword [m]` at address size 32, `m` not rip-relative. -/
def CmovM64AAny (i : Instr) : Prop :=
  ∃ cc d bo ix e, i = .regular .W32 .W64 (.cmovcc cc (.low d .W64)
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `cmovcc r32, dword [m]` at address size 32, `m` not rip-relative. -/
def CmovM32AAny (i : Instr) : Prop :=
  ∃ cc d bo ix e, i = .regular .W32 .W32 (.cmovcc cc (.low d .W32)
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

section Kraken
variable [Host] (k : Nat) (cc : CondCode) (d : Reg64) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem cmovM64AAny_instrEffect :
    (instrEffect k (.regular .W32 .W64 (.cmovcc cc (.low d .W64)
        (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => .done ⟨{ d' with regs := (d'.regs.set64 d
          (if cc.interp d'.status then v else d'.regs.get (.low d .W64))) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem cmovM32AAny_instrEffect :
    (instrEffect k (.regular .W32 .W32 (.cmovcc cc (.low d .W32)
        (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun v d' => .done ⟨{ d' with regs := (d'.regs.set64 d
          ((if cc.interp d'.status then v else d'.regs.get (.low d .W32)).zeroExtend 64)) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

theorem instrSim_cmovM64AAny : InstrSimFor Enc.enc CmovM64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨cc, d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := true)
    (opc := [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (Enc.regNum
      d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [cmovM64AAny_instrEffect] at hstep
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
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => cmov_modrm_pfA o1 o2 pn)
    (cmov_op_facts o1 o2 0).2.2.2.2.2 hmbm hsib M (by simp; omega)
  have hrun := cmov64_67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) hW o1 o2
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) hf
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, o3, hcond, zx_mem64_self, rbAcc8_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_cmovcc67_run o1 o2 σ).trans hrun)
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

theorem instrSim_cmovM32AAny : InstrSimFor Enc.enc CmovM32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨cc, d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := false)
    (opc := [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, UInt8.ofNat (0x40 + Enc.ccNum cc)]) (Enc.regNum
      d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [cmovM32AAny_instrEffect] at hstep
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
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => cmov_modrm_pfA o1 o2 pn)
    (cmov_op_facts o1 o2 0).2.2.2.2.2 hmbm hsib M (by simp; omega)
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  have hrun := cmov32_67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW o1 o2
    (fun seg hs => operand_mem67_run hm 4 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _))
    (by rw [hreg, hrd]; exact hR.regs.1 d) hf
  rw [hreg, hrd, o3, hcond, zx_mem32_self, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_cmovcc67_run o1 o2 σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `imul r64, qword [m]` at address size 32, `m` not rip-relative. -/
def ImulRM64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (.mem
    ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

/-- `imul r32, dword [m]` at address size 32, `m` not rip-relative. -/
def ImulRM32AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W32 (.imul none (.reg (.low d .W32)) (.regOrMem (.mem
    ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

section Kraken
variable [Host] (k : Nat) (d : Reg64) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem imulRM64AAny_instrEffect :
    (instrEffect k (.regular .W32 .W64 (.imul none (.reg (.low d .W64))
        (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W64 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set64 d (dat.regs.get64 d * v)
        status := { cf := (dat.regs.get64 d * v).signed != (dat.regs.get64 d).signed * v.signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get64 d * v).signed != (dat.regs.get64 d).signed * v.signed } },
       nextPc k⟩)).All P := by
  rw [← get_low64]
  exact Iff.rfl

theorem imulRM32AAny_instrEffect :
    (instrEffect k (.regular .W32 .W32 (.imul none (.reg (.low d .W32))
        (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W32 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set64 d ((dat.regs.get (.low d .W32) * v).zeroExtend 64)
        status := { cf := (dat.regs.get (.low d .W32) * v).signed !=
                      (dat.regs.get (.low d .W32)).signed * v.signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low d .W32) * v).signed !=
                      (dat.regs.get (.low d .W32)).signed * v.signed } },
       nextPc k⟩)).All P :=
  Iff.rfl

end Kraken

theorem instrSim_imulRM64AAny : InstrSimFor Enc.enc ImulRM64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := true)
    (opc := [0x0f, 0xaf]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xaf]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRM64AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xaf) hrx ⟨t, by simp [ht]⟩
    hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul64_67_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) hW
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _)
    (by rw [hreg, hrd]; exact hR.regs.1 d) hf
  rw [hreg, hrd, rbAcc8_ofBytes] at hexec
  have hrun := hfde.trans ((dispatch_imulAF67_run σ).trans hexec)
  rw [← hl'] at hrun
  generalize s.data.regs.get64 d = A at hstep hrun
  generalize BitVec.ofInt 64 (Int.ofBytes bs1) = B at hstep hrun
  have hcf : ((B * A).toInt != B.toInt * A.toInt) = ((A * B).signed != A.signed * B.signed) := by
    rw [Int.mul_comm, BitVec.mul_comm]; rfl
  rw [hcf, BitVec.mul_comm B A, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD z, ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_imulRM32AAny : InstrSimFor Enc.enc ImulRM32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := false)
    (opc := [0x0f, 0xaf]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xaf]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRM32AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xaf) hrx ⟨t, by simp [ht]⟩
    hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul32_67_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn)
    (pfA_opr 0x0F#8 pn) hW
    (fun seg hs => operand_mem67_run hm 4 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _)
    (by rw [hreg, hrd]; exact hR.regs.1 d) hf
  rw [hreg, hrd, sw32_zx64, rbAccN_ofBytes] at hexec
  have hrun := hfde.trans ((dispatch_imulAF67_run σ).trans hexec)
  rw [← hl'] at hrun
  rw [get_low32] at hstep
  generalize (s.data.regs.get64 d).setWidth 32 = A at hstep hrun
  generalize BitVec.ofInt (8 * 4) (Int.ofBytes bs1) = B at hstep hrun
  have hcf : ((B * A).toInt != B.toInt * A.toInt) = ((A * B).signed != A.signed * B.signed) := by
    rw [Int.mul_comm, BitVec.mul_comm]; rfl
  rw [hcf, BitVec.mul_comm B A, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD z, ← bool_to_bits_getLsbD sg] at hrun
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-- `mul qword [m]` at address size 32, `m` not rip-relative. -/
def MulM64AAny (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W64 (.mul (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `mul dword [m]` at address size 32, `m` not rip-relative. -/
def MulM32AAny (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W32 (.mul (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- One-operand `imul qword [m]` at address size 32, `m` not rip-relative. -/
def Imul1M64AAny (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W64 (.imul1 (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- One-operand `imul dword [m]` at address size 32, `m` not rip-relative. -/
def Imul1M32AAny (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W32 (.imul1 (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem mulM64AAny_instrEffect :
    (instrEffect k (.regular .W32 .W64 (.mul (.mem mA))) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W64 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := (d'.regs.set64 .rax (dat.regs.get64 .rax * v)).set64 .rdx
          (BitVec.ofInt 64 (((dat.regs.get64 .rax).unsigned * v.unsigned) >>> 64))
        status := { cf := (dat.regs.get64 .rax * v).unsigned !=
                      (dat.regs.get64 .rax).unsigned * v.unsigned,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get64 .rax * v).unsigned !=
                      (dat.regs.get64 .rax).unsigned * v.unsigned } },
       nextPc k⟩)).All P := by
  rw [← get_low64]
  exact Iff.rfl

theorem mulM32AAny_instrEffect :
    (instrEffect k (.regular .W32 .W32 (.mul (.mem mA))) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W32 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := (d'.regs.set64 .rax ((dat.regs.get (.low .rax .W32) * v).zeroExtend 64)).set64
          .rdx ((BitVec.ofInt 32 (((dat.regs.get (.low .rax .W32)).unsigned * v.unsigned) >>>
            32)).zeroExtend 64)
        status := { cf := (dat.regs.get (.low .rax .W32) * v).unsigned !=
                      (dat.regs.get (.low .rax .W32)).unsigned * v.unsigned,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W32) * v).unsigned !=
                      (dat.regs.get (.low .rax .W32)).unsigned * v.unsigned } },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem imul1M64AAny_instrEffect :
    (instrEffect k (.regular .W32 .W64 (.imul1 (.mem mA))) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W64 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := (d'.regs.set64 .rax ((BitVec.ofInt 128
            ((dat.regs.get64 .rax).toInt * v.toInt)).take 64)).set64 .rdx
          (((BitVec.ofInt 128 ((dat.regs.get64 .rax).toInt * v.toInt)).drop 64).setWidth 64)
        status := { cf := (dat.regs.get64 .rax).toInt * v.toInt !=
                      (BitVec.ofInt 64 ((dat.regs.get64 .rax).toInt * v.toInt)).toInt,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get64 .rax).toInt * v.toInt !=
                      (BitVec.ofInt 64 ((dat.regs.get64 .rax).toInt * v.toInt)).toInt } },
       nextPc k⟩)).All P := by
  rw [← get_low64]
  exact Iff.rfl

theorem imul1M32AAny_instrEffect :
    (instrEffect k (.regular .W32 .W32 (.imul1 (.mem mA))) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W32 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := (d'.regs.set64 .rax (((BitVec.ofInt 64 ((dat.regs.get (.low .rax .W32)).toInt *
            v.toInt)).take 32).zeroExtend 64)).set64 .rdx
          ((((BitVec.ofInt 64 ((dat.regs.get (.low .rax .W32)).toInt *
            v.toInt)).drop 32).setWidth 32).zeroExtend 64)
        status := { cf := (dat.regs.get (.low .rax .W32)).toInt * v.toInt !=
                      (BitVec.ofInt 32 ((dat.regs.get (.low .rax .W32)).toInt * v.toInt)).toInt,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W32)).toInt * v.toInt !=
                      (BitVec.ofInt 32 ((dat.regs.get (.low .rax .W32)).toInt *
                        v.toInt)).toInt } },
       nextPc k⟩)).All P :=
  Iff.rfl

end Kraken

theorem instrSim_mulM64AAny : InstrSimFor Enc.enc MulM64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ :=
    enc_gshape32 (pre := []) (W := true) (opc := [0xf7])
    (rc := Enc.digit 4) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xf7]) 4 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [mulM64AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  simp only [↓reduceIte] at hopr
  obtain ⟨p, a, z, sg, cs, hexec⟩ := mul64_67_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hreg hf (hR.regs.1 .rax)
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _)
  rw [rbAcc8_ofBytes] at hexec
  have hrun := hfde.trans hexec
  rw [← hl'] at hrun
  rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  rw [krMulHi64, krMulCf64] at hstep
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_mulM32AAny : InstrSimFor Enc.enc MulM32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := false)
    (opc := [0xf7])
    (rc := Enc.digit 4) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xf7]) 4 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [mulM32AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  simp only [↓reduceIte] at hopr
  obtain ⟨p, a, z, sg, cs, hexec⟩ := mul32_67_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega))
    hlck hadr hseg hopr hW hreg hf (hR.regs.1 .rax)
    (fun seg hs => operand_mem67_run hm 4 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _)
  rw [sw32_zx64, rbAccN_ofBytes] at hexec
  have hrun := hfde.trans hexec
  rw [← hl'] at hrun
  rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  rw [get_low32, krMulHi32, krMulCf32] at hstep
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_imul1M64AAny : InstrSimFor Enc.enc Imul1M64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ :=
    enc_gshape32 (pre := []) (W := true) (opc := [0xf7])
    (rc := Enc.digit 5) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xf7]) 5 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imul1M64AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  simp only [↓reduceIte] at hopr
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul1_64_67_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hreg hf (hR.regs.1 .rax)
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _)
  rw [rbAcc8_ofBytes] at hexec
  have hrun := hfde.trans hexec
  rw [← hl'] at hrun
  rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  rw [krImulLo64, krImulHi64, krImulCf64] at hstep
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_imul1M32AAny : InstrSimFor Enc.enc Imul1M32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := false)
    (opc := [0xf7])
    (rc := Enc.digit 5) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xf7]) 5 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imul1M32AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  simp only [↓reduceIte] at hopr
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul1_32_67_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega))
    hlck hadr hseg hopr hW hreg hf (hR.regs.1 .rax)
    (fun seg hs => operand_mem67_run hm 4 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _)
  rw [sw32_zx64, rbAccN_ofBytes] at hexec
  have hrun := hfde.trans hexec
  rw [← hl'] at hrun
  rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
    ← bool_to_bits_getLsbD sg] at hrun
  rw [get_low32, krImulLo32, krImulHi32, krImulCf32] at hstep
  obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
  exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-! ## From `Sim/Forms/AddrAny/AluCarry32A.lean` -/

def AdcRM64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.adc (.reg (.low d .W64))
    (.regOrMem (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

/-- `sbb r64, qword [m]` at address size 32. -/
def SbbRM64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.sbb (.reg (.low d .W64))
    (.regOrMem (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

theorem adcRM64AAny_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.adc (.reg (.low d .W64)) (.regOrMem (.mem mA)))) dat).All
        P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
      .W64
      (fun v d' => .done ⟨{ d' with
            status := .from_result (v + d'.regs.get (.low d .W64) +
                BitVec.ofNat 64 d'.status.cf.toNat) {
              cf := (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat).unsigned !=
                v.unsigned + (d'.regs.get (.low d .W64)).unsigned + (d'.status.cf.toNat : Int)
              af := ((v + d'.regs.get (.low d .W64) +
                  BitVec.ofNat 64 d'.status.cf.toNat).take 4).unsigned !=
                (v.take 4).unsigned + ((d'.regs.get (.low d .W64)).take 4).unsigned +
                  (d'.status.cf.toNat : Int),
              of := (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat).signed !=
                v.signed + (d'.regs.get (.low d .W64)).signed + (d'.status.cf.toNat : Int) }
            regs := d'.regs.set (.low d .W64)
              (v + d'.regs.get (.low d .W64) + BitVec.ofNat 64 d'.status.cf.toNat) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem sbbRM64AAny_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.sbb (.reg (.low d .W64)) (.regOrMem (.mem mA)))) dat).All
        P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
      .W64
      (fun v d' => .done ⟨{ d' with
            status := .from_result (d'.regs.get (.low d .W64) - v -
                BitVec.ofNat 64 d'.status.cf.toNat) {
              cf := (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat).unsigned !=
                (d'.regs.get (.low d .W64)).unsigned - v.unsigned - (d'.status.cf.toNat : Int)
              af := ((d'.regs.get (.low d .W64) - v -
                  BitVec.ofNat 64 d'.status.cf.toNat).take 4).unsigned !=
                ((d'.regs.get (.low d .W64)).take 4).unsigned - (v.take 4).unsigned -
                  (d'.status.cf.toNat : Int),
              of := (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat).signed !=
                (d'.regs.get (.low d .W64)).signed - v.signed - (d'.status.cf.toNat : Int) }
            regs := d'.regs.set (.low d .W64)
              (d'.regs.get (.low d .W64) - v - BitVec.ofNat 64 d'.status.cf.toNat) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_adcRM64AAny : InstrSimFor Enc.enc AdcRM64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x13]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [adcRM64AAny_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb hstep
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 2 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (adcRes A B (cfIn f), adcFlags A B (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [hv]; exact gpr_adc_spec_8_run' A B f σ'
  have hrun := alu67_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 2 (dispatch_13_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hA) hspec
  rw [hreg, hri.1] at hrun
  have hpre := hfde.trans hrun
  rw [hl'.symm] at hpre
  unfold aluWriteGE at hpre
  simp only [show (2 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpre
  rw [adcFlags, cfIn_eq h0] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  exact carry64_post hR hf d _ (hcan _ (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ
    (by rw [adc_res_comm]; rfl) rfl (adc_status64 A B _) rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_sbbRM64AAny : InstrSimFor Enc.enc SbbRM64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x1b]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [sbbRM64AAny_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb hstep
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 6 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (sbbRes A B (cfIn f), sbbFlags A B (cfIn f) f, 0#32) σ' := fun σ' => by
    rw [hv]; exact gpr_sbb_spec_8_run' A B f σ'
  have hrun := alu67_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 6 (dispatch_1B_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hA) hspec
  rw [hreg, hri.1] at hrun
  have hpre := hfde.trans hrun
  rw [hl'.symm] at hpre
  unfold aluWriteGE at hpre
  simp only [show (6 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpre
  rw [sbbFlags, cfIn_eq h0] at hpre
  obtain ⟨hQ, hC⟩ := hstep
  exact carry64_post hR hf d _ (hcan _ (Nat.le_refl _)) _ _ _ _ _ _ hpre hQ rfl rfl
    (sbb_status64 A B _) rfl rfl (by simp [hlen, ← hpc]) hC.1

/-! ## From `Sim/Forms/AddrAny/Misc32A.lean` -/

def Movsxd64MAAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.movsx (.reg (.low d .W64))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W32))

theorem movsxM64AAny_instrEffect [Host] (k : Nat) (d : Reg64) (m : Width) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.movsx (.reg (.low d .W64))
        (.mem mA : RegOrMem m))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) m
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.signExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsxd64MAAny : InstrSimFor Enc.enc Movsxd64MAAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := true)
    (opc := [0x63]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x63]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsxM64AAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hrun := movsxd67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega)) hadr hseg hW
    (fun seg hs => operand_mem67_run hm 4 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sxd_mem, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsxd hlck σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `jmp [m]` at address size 32, `m` not rip-relative. -/
def JmpMemAAny (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W64 (.jmp (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `call [m]` at address size 32, `m` not rip-relative. -/
def CallMemAAny (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W64 (.call (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem jmpMemAAny_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W64 (.jmp (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun t d => .done ⟨d, Int64.ofBitVec t⟩)).All P :=
  Iff.rfl

theorem callMemAAny_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W64 (.call (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun t d => ({ d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp - Width.W64.bytesv) }.store
        (d.regs.get64 .rsp - Width.W64.bytesv) (w := .W64)
        (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)).toBitVec
        (fun d' => Effects.done ⟨d', Int64.ofBitVec t⟩)))).All P :=
  Iff.rfl

end Kraken

theorem instrSim_jmpMemAAny : InstrSimFor Enc.enc JmpMemAAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := false)
    (opc := [0xff]) (rc := Enc.digit 4) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.branchOp]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xff]) 4 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [jmpMemAAny_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [← hlen] at hl8
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  have htc : Canonical (BitVec.ofInt 64 (Int.ofBytes bs8)) := by simpa using hC.1
  have hrun := jmp_ff67_exec_run hm M n (by omega) (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (hreg.trans rfl)
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip hcw (fun j => (bs8[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [hv]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]) htc
  exact sim_jmp_rip hR (hfde.trans hrun) hQ rfl (by simp) hC.1

theorem instrSim_callMemAAny : InstrSimFor Enc.enc CallMemAAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (pre := []) (W := false)
    (opc := [0xff]) (rc := Enc.digit 2) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.branchOp]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xff]) 2 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [callMemAAny_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store64_all hstep
  rw [← hlen] at hl8
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  have htc : Canonical (BitVec.ofInt 64 (Int.ofBytes bs8)) := by simpa using hC.1
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hlw
  obtain ⟨hcs, -⟩ := MemAgree.load hR.dmem hlw
  have hs : ∀ j ≤ 7, Canonical (s.data.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W64]; exact hcs j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := call_ff67_exec_run_pf hm hrip M n (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) (hreg.trans rfl)
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip hcw (fun j => (bs8[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [hv]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]) htc (hR.regs.1 .rsp) hs
  rw [hnext, ← bytesv_W64] at hrun
  exact sim_call_post hR he hwin (hfde.trans hrun) hQ (by simp) hC.1

end KrakenRefinement.Sim.AddrAny
