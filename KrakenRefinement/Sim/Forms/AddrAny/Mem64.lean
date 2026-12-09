import KrakenRefinement.Sim.Forms.AddrAny.Mov32Xor
import KrakenRefinement.Sim.Forms.AluCarry.RM64
import KrakenRefinement.Model.Lib.AddrAnyPf

/-!
# Stage S7: `mov r64, m`, `mov m, r64`, `lea r64, m`, `xor`/`adc`/`sbb r64, m` with any operand

The 64-bit forms whose earlier proofs (`Sim/Forms/MovLoad.lean`, `MovStore.lean`,
`MemAlu/Lea.lean`, `MemAlu/XorRM.lean`, `AluCarry/RM64.lean`) decode the operand with
`memOperand` for a base register only. Here they follow the `MemIx` pattern
(`Sim/Forms/MemIx/Mov32Xor.lean`): `enc_gshape` and `operand_any` (`Sim/Lib/AddrAny.lean`) for
the bytes and the operand, `decode_one` for the decode, and the model lemmas at any prefix vector
of `Model/Lib/AddrAnyPf.lean` for the execution. Every address-size-64 operand: base with or
without index, base-less (absolute or index only) and rip-relative.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemAlu
open KrakenRefinement.Model.Addr32 KrakenRefinement.Model.MemIx KrakenRefinement.Model.AddrAny
open KrakenRefinement.Model.AluCarry
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.MemAlu KrakenRefinement.Sim.AluCarry
open KrakenRefinement.Sim.MemIx

namespace KrakenRefinement.Sim.AddrAny

/-- `mov r64, qword [m]`. -/
def MovLoad64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.mem mA)))

/-- `mov qword [m], r64`. -/
def MovStore64Any (i : Instr) : Prop :=
  ∃ r mA, i = .regular .W64 .W64 (.mov (.mem mA) (.regOrMem (.reg (.low r .W64))))

/-- `lea r64, [m]`. -/
def Lea64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.lea (.low d .W64) mA)

/-- `xor r64, qword [m]`. -/
def XorRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.xor (.reg (.low d .W64)) (.regOrMem (.mem mA)))

/-- `adc r64, qword [m]`. -/
def AdcRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.adc (.reg (.low d .W64)) (.regOrMem (.mem mA)))

/-- `sbb r64, qword [m]`. -/
def SbbRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.sbb (.reg (.low d .W64)) (.regOrMem (.mem mA)))

section Kraken
variable [Host] (k : Nat) (d : Reg64) (mA : AddrExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem movLoad64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.mov (.reg (.low d .W64))
        (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (addrMA k mA dat) .W64
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d v },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem movStore64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.mov (.mem mA)
        (.regOrMem (.reg (.low d .W64))))) dat).All P ↔
    (dat.store (addrMA k mA dat) (w := .W64) (dat.regs.get64 d) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low64]; exact Iff.rfl

theorem lea64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.lea (.low d .W64) mA)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (addrMA k mA dat) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  simp only [addrMA, krAddrAny, BitVec.zeroExtend_eq_setWidth]
  exact Iff.rfl

end Kraken

/-! ## The obligations -/

theorem instrSim_movLoad64Any : InstrSimFor Enc.enc MovLoad64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x8b]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movLoad64Any_instrEffect] at hstep
  obtain ⟨bsm, hlm, hQ, hC⟩ := load64_all hstep
  simp only [addrMA] at hlm
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hlm
  rw [← hlen] at hcw hmb hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := mov_load64_pf_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hmod3 (hea M 0#3 (by simp; omega) rfl)
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj)
  rw [hreg, hri.1, rbAcc8_ofBytes] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movStore64Any : InstrSimFor Enc.enc MovStore64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x89]) (Enc.regNum r) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore64Any_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  simp only [addrMA] at hl8 hQ hC
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov_store64_pf_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hmod3 (hea M 0#3 (by simp; omega) rfl)
    (fun j hj => hcw j (by omega)) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_store_rip hR he hwin hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_lea64Any : InstrSimFor Enc.enc Lea64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x8d]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [lea64Any_instrEffect] at hstep
  simp only [addrMA] at hstep
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, -, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := lea64_pf_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hW hmod3 (hea M 0#3 (by simp; omega) rfl)
  rw [hreg, hri.1] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem dispatch_13_lck [SailChoice] {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0)
    (sr tr rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x13#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 2 .Mode_64bit sr tr pf rex 0x13#8 modrm sib := by
  rw [dispatch_13_raw]; simp [hlck]

theorem dispatch_1B_lck [SailChoice] {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0)
    (sr tr rex modrm sib) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex 0x1B#8 modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e 6 .Mode_64bit sr tr pf rex 0x1B#8 modrm sib := by
  rw [dispatch_1B_raw]; simp [hlck]

theorem instrSim_xorRM64Any : InstrSimFor Enc.enc XorRM64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x33]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb hstep
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    rw [hv]; simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  have hrun := alu_ge_mem_pf_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 5 (dispatch_33_lck hlck · · _ _ _) (hea M 0#3 (by simp; omega) rfl)
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hA) hspec
  rw [hreg, hri.1] at hrun
  have hpre := hfde.trans hrun
  rw [hl'.symm] at hpre
  unfold aluWriteGE at hpre
  simp only [show (5 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpre
  exact logic_gpr_finish hR d hf (hcan _ (Nat.le_refl _)) hpre _ hstep (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [hlen, ← hpc])

theorem instrSim_adcRM64Any : InstrSimFor Enc.enc AdcRM64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x13]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [adcRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb hstep
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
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
  have hrun := alu_ge_mem_pf_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 2 (dispatch_13_lck hlck · · _ _ _) (hea M 0#3 (by simp; omega) rfl)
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

theorem instrSim_sbbRM64Any : InstrSimFor Enc.enc SbbRM64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x1b]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [sbbRM_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, h0, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb hstep
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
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
  have hrun := alu_ge_mem_pf_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 6 (dispatch_1B_lck hlck · · _ _ _) (hea M 0#3 (by simp; omega) rfl)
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

end KrakenRefinement.Sim.AddrAny
