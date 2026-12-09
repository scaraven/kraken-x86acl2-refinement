import KrakenRefinement.Sim.Forms.MemSrc.Movx
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage S7: `movsx r32, m8/m16` and `movzx r64, m8/m16` with any address-size-64 operand

`Movsx8M32Any`, `Movsx16M32Any`, `Movzx8M64Any`, `Movzx16M64Any`: the proofs of the `MemSrc`
forms (`Sim/Forms/MemSrc/Movx.lean`) with the generic operand lemmas `enc_gshape` and
`operand_any` (`Sim/Lib/AddrAny.lean`) in place of `enc_ashape_ix` and `operand_ix`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.ExtMisc
open KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny


/-- `movsx r32, byte [m]`. -/
def Movsx8M32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.movsx (.reg (.low d .W32))
    (.mem mA : RegOrMem .W8))

/-- `movsx r32, word [m]`. -/
def Movsx16M32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.movsx (.reg (.low d .W32))
    (.mem mA : RegOrMem .W16))

/-- `movzx r64, byte [m]`. -/
def Movzx8M64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.movzx (.reg (.low d .W64))
    (.mem mA : RegOrMem .W8))

/-- `movzx r64, word [m]`. -/
def Movzx16M64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.movzx (.reg (.low d .W64))
    (.mem mA : RegOrMem .W16))

section Kraken
variable [Host] (k : Nat) (d : Reg64) (dat : MachineData) (P : MachineState → Prop)

theorem movsxM32Any_instrEffect (m : Width) (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W32 (.movsx (.reg (.low d .W32))
        (.mem mA : RegOrMem m))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) m
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.signExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem movzxM64Any_instrEffect (m : Width) (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W64 (.movzx (.reg (.low d .W64))
        (.mem mA : RegOrMem m))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) m
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Values -/




/-! ## The forms -/

theorem instrSim_movsx8M32Any : InstrSimFor Enc.enc Movsx8M32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0x0f, 0xbe]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0x0f, 0xbe]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsxM32Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    hmbm hsib M (by simp; omega)
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := movsx_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xBE#8 (.inl rfl) 1 rfl
    (fun seg hs => operand_mem_run hm 1 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_mem8_32, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movsx16M32Any : InstrSimFor Enc.enc Movsx16M32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0x0f, 0xbf]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0x0f, 0xbf]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movsxM32Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    hmbm hsib M (by simp; omega)
  have hrun := movsx_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) (pfOf_opr 0x0F#8 pn) hW 0xBF#8 (.inr rfl) 2 rfl
    (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, sx_mem16_32, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movsx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx8M64Any : InstrSimFor Enc.enc Movzx8M64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := true)
    (opc := [0x0f, 0xb6]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0x0f, 0xb6]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzxM64Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    hmbm hsib M (by simp; omega)
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := movzx64_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) hW 0xB6#8 1 rfl
    (fun seg hs => operand_mem_run hm 1 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, zx_mem64 (by decide), rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movzx16M64Any : InstrSimFor Enc.enc Movzx16M64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := true)
    (opc := [0x0f, 0xb7]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.movxOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0x0f, 0xb7]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzxM64Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    hmbm hsib M (by simp; omega)
  have hrun := movzx64_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) hW 0xB7#8 2 rfl
    (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, zx_mem64 (by decide), rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AddrAny
