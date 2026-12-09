import KrakenRefinement.Sim.Forms.Addr32.Movzx
import KrakenRefinement.Sim.Forms.MemSrc.Movx
import KrakenRefinement.Model.Lib.AddrAny32

/-!
# Stage S7 (address size 32): `movsx r64/r32, m8/m16` (`67 [REX] 0F BE/BF /r`)

The address-size-32 variants of the memory `movsx` forms outside B-3 (`Movsx8M64`, `Movsx16M64`
of E4 and `Movsx8M32`, `Movsx16M32` of S5): Kraken loads 1 (2) bytes at its address-size-32
address `krAddrIx32` and writes them sign-extended; the model reads them at the effective address
at `p4 = true` (`opAt_p4`, `krAddrIx32_eq`, the E5 bridge of `Sim/Forms/Addr32/`) and runs
`x86_movsx` after the decode with `adr = 67` (`movsx67_exec_run`). Base register with or without
an index, every destination, displacement and hint, as the B-3 forms.

The predicates of this file are not disjuncts of `S_addrAny`: each is contained in the `…AAny`
predicate of its cell (base `some b`), which is; their proofs and lemmas are used by the
`…AAny` files.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Model.AddrAny
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Addr32 KrakenRefinement.Sim.ExtMisc
open KrakenRefinement.Sim.MemSrc

namespace KrakenRefinement.Sim.AddrAny

theorem dispatch_movsx67 [SailChoice] {pm sr tr pn mp rex modrm sib} (op : BitVec 8)
    (hop : op = 0xBE#8 ∨ op = 0xBF#8) (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfA 0x0F#8 pn) mp rex op modrm sib).run σ =
      (x86_movsx pm sr tr (pfA 0x0F#8 pn) rex op modrm sib).run σ := by
  rcases hop with rfl | rfl
  · rw [dispatch_BE, pfA_lck]; simp
  · rw [dispatch_BF, pfA_lck]; simp

/-- `movsx r64, byte [b + ix + e]` at address size 32. -/
def Movsx8M64A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W64 (.movsx (.reg (.low d .W64))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))

theorem movsx8M64A_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W32 .W64 (.movsx (.reg (.low d .W64))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.signExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsx8M64A : InstrSimFor Enc.enc Movsx8M64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 (pre := []) (W := true)
    (opc := [0x0f, 0xbe]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xbe]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsx8M64A_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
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

/-- `movsx r64, word [b + ix + e]` at address size 32. -/
def Movsx16M64A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W64 (.movsx (.reg (.low d .W64))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))

theorem movsx16M64A_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W32 .W64 (.movsx (.reg (.low d .W64))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.signExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsx16M64A : InstrSimFor Enc.enc Movsx16M64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 (pre := []) (W := true)
    (opc := [0x0f, 0xbf]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xbf]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsx16M64A_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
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

/-- `movsx r32, byte [b + ix + e]` at address size 32. -/
def Movsx8M32A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W32 (.movsx (.reg (.low d .W32))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))

theorem movsx8M32A_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W32 .W32 (.movsx (.reg (.low d .W32))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.signExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsx8M32A : InstrSimFor Enc.enc Movsx8M32A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 (pre := []) (W := false)
    (opc := [0x0f, 0xbe]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xbe]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsx8M32A_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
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

/-- `movsx r32, word [b + ix + e]` at address size 32. -/
def Movsx16M32A (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W32 .W32 (.movsx (.reg (.low d .W32))
    (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))

theorem movsx16M32A_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W32 .W32 (.movsx (.reg (.low d .W32))
        (.mem ⟨some (.reg b), ix, e⟩ : RegOrMem .W16))) dat).All P ↔
    (dat.load (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.signExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movsx16M32A : InstrSimFor Enc.enc Movsx16M32A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 (pre := []) (W := false)
    (opc := [0x0f, 0xbf]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xbf]) (Enc.regNum d) b ix _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsx16M32A_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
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

end KrakenRefinement.Sim.AddrAny
