import KrakenRefinement.Sim.Forms.MemSrc.Mul
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage S7: `mul m` and one-operand `imul m` at 64 and 32 bits with any address-size-64 operand

`MulM64Any`, `MulM32Any`, `Imul1M64Any`, `Imul1M32Any`: the proofs of the `MemSrc` forms
(`Sim/Forms/MemSrc/Mul.lean`) with the generic operand lemmas `enc_gshape` and `operand_any`
(`Sim/Lib/AddrAny.lean`) in place of `enc_ashape_ix` and `operand_ix`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Unary2
open KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny

/-- `mul qword [m]`. -/
def MulM64Any (i : Instr) : Prop := ∃ mA, i = .regular .W64 .W64 (.mul (.mem mA))

/-- `mul dword [m]`. -/
def MulM32Any (i : Instr) : Prop := ∃ mA, i = .regular .W64 .W32 (.mul (.mem mA))

/-- One-operand `imul qword [m]`. -/
def Imul1M64Any (i : Instr) : Prop := ∃ mA, i = .regular .W64 .W64 (.imul1 (.mem mA))

/-- One-operand `imul dword [m]`. -/
def Imul1M32Any (i : Instr) : Prop := ∃ mA, i = .regular .W64 .W32 (.imul1 (.mem mA))

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem mulM64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.mul (.mem mA))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W64 (fun v d' =>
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

theorem mulM32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.mul (.mem mA))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W32 (fun v d' =>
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

theorem imul1M64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.imul1 (.mem mA))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W64 (fun v d' =>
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

theorem imul1M32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.imul1 (.mem mA))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W32 (fun v d' =>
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

theorem sw32_zx64 (x : BitVec (8 * 4)) : (x.zeroExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem instrSim_mulM64Any : InstrSimFor Enc.enc MulM64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := true) (opc := [0xf7])
    (rc := Enc.digit 4) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0xf7]) 4 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [mulM64Any_instrEffect] at hstep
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
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  simp only [↓reduceIte] at hopr
  obtain ⟨p, a, z, sg, cs, hexec⟩ := mul64_exec_run' hm M n hn (by omega)
    (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hreg hf (hR.regs.1 .rax)
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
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

theorem instrSim_mulM32Any : InstrSimFor Enc.enc MulM32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0xf7])
    (rc := Enc.digit 4) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0xf7]) 4 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [mulM32Any_instrEffect] at hstep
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
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  simp only [↓reduceIte] at hopr
  obtain ⟨p, a, z, sg, cs, hexec⟩ := mul32_exec_run' hm M n hn (by omega)
    (fun j hj => hcan j (by omega))
    hlck hadr hseg hopr hW hreg hf (hR.regs.1 .rax)
    (fun seg hs => operand_mem_run hm 4 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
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

theorem instrSim_imul1M64Any : InstrSimFor Enc.enc Imul1M64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := true) (opc := [0xf7])
    (rc := Enc.digit 5) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0xf7]) 5 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imul1M64Any_instrEffect] at hstep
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
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  simp only [↓reduceIte] at hopr
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul1_64_exec_run' hm M n hn (by omega)
    (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hreg hf (hR.regs.1 .rax)
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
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

theorem instrSim_imul1M32Any : InstrSimFor Enc.enc Imul1M32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0xf7])
    (rc := Enc.digit 5) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.unaryOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0xf7]) 5 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imul1M32Any_instrEffect] at hstep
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
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  simp only [↓reduceIte] at hopr
  obtain ⟨p, a, z, sg, cs, hexec⟩ := imul1_32_exec_run' hm M n hn (by omega)
    (fun j hj => hcan j (by omega))
    hlck hadr hseg hopr hW hreg hf (hR.regs.1 .rax)
    (fun seg hs => operand_mem_run hm 4 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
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

end KrakenRefinement.Sim.AddrAny
