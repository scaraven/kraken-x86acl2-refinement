import KrakenRefinement.Sim.Forms.MemSrc.Imul
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage S7: two-operand `imul r64/r32, m` with any address-size-64 operand

`ImulRM64Any`, `ImulRM32Any`: the proofs of `ImulRM64`/`ImulRM32` (`Sim/Forms/MemSrc/Imul.lean`)
with the generic operand lemmas `enc_gshape` and `operand_any` (`Sim/Lib/AddrAny.lean`) in place
of `enc_ashape_ix` and `operand_ix`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny


/-- `imul r64, qword [m]`. -/
def ImulRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.imul none (.reg (.low d .W64)) (.regOrMem ((.mem mA))))

/-- `imul r32, dword [m]`. -/
def ImulRM32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.imul none (.reg (.low d .W32)) (.regOrMem ((.mem mA))))

section Kraken
variable [Host] (k : Nat) (d : Reg64) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem imulRM64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.imul none (.reg (.low d .W64))
        (.regOrMem ((.mem mA))))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W64 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set64 d (dat.regs.get64 d * v)
        status := { cf := (dat.regs.get64 d * v).signed != (dat.regs.get64 d).signed * v.signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get64 d * v).signed != (dat.regs.get64 d).signed * v.signed } },
       nextPc k⟩)).All P := by
  rw [← get_low64]
  exact Iff.rfl

theorem imulRM32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.imul none (.reg (.low d .W32))
        (.regOrMem ((.mem mA))))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W32 (fun v d' =>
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

theorem instrSim_imulRM64Any : InstrSimFor Enc.enc ImulRM64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := true)
    (opc := [0x0f, 0xaf]) (rc := Enc.regCode (.low d .W64)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0x0f, 0xaf]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRM64Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => AluReg.imulAF_modrm pn) (by decide)
    hmbm hsib M (by simp; omega)
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul64_exec_run' hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn) hW
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _)
    (by rw [hreg, hrd]; exact hR.regs.1 d) hf
  rw [hreg, hrd, rbAcc8_ofBytes] at hexec
  have hrun := hfde.trans ((dispatch_imulAF_run σ).trans hexec)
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

theorem instrSim_imulRM32Any : InstrSimFor Enc.enc ImulRM32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0x0f, 0xaf]) (rc := Enc.regCode (.low d .W32)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0x0f, 0xaf]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRM32Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => AluReg.imulAF_modrm pn) (by decide)
    hmbm hsib M (by simp; omega)
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul32_exec_run' hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) (pfOf_adr 0x0F#8 pn) (pfOf_seg 0x0F#8 pn)
    (pfOf_opr 0x0F#8 pn) hW
    (fun seg hs => operand_mem_run hm 4 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _)
    (by rw [hreg, hrd]; exact hR.regs.1 d) hf
  rw [hreg, hrd, sw32_zx64, rbAccN_ofBytes] at hexec
  have hrun := hfde.trans ((dispatch_imulAF_run σ).trans hexec)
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

end KrakenRefinement.Sim.AddrAny
