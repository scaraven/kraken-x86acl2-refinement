import KrakenRefinement.Sim.Forms.NarrowMul.Sim
import KrakenRefinement.Sim.Forms.MemSrc.Mul
import KrakenRefinement.Model.Forms.T4.MulM

/-!
# Stage T4 (round 3): one-operand `mul`/`imul` with a memory operand at widths 8 and 16

`NarrowMulM o w`: `mul`/`imul` (`o : MOp`, S6) on `byte`/`word [b + e]` or `[b + x*s + e]` at
address size 64 (`[REX] F6 /4|/5`, `66 [REX] F7 /4|/5`). Kraken (`Sem`, `.mul`, `.imul1`) reads
`al`/`ax`, loads the operand, and writes as S6's register forms do (`ax` at width 8; `ax`, then
`dx` at width 16); CF = OF = "the product does not fit", SF ZF AF PF undefined. The proof joins
S5's memory-source recipe (`enc_ashape_ix`, `load8_all`/`load16_all`, `operand_ix`, `decode_one`,
`operand_mem_run`) with S6's register writes (`ncorr_16`, `set_narrow`, `set2_narrow`) and the
model handlers of `Model/Forms/T4/MulM.lean`.
-/

open Kraken (Labels)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NarrowMul KrakenRefinement.Model.T4
open KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.Unary2 KrakenRefinement.Sim.NarrowMul
open KrakenRefinement.Sim.MemSrc

namespace KrakenRefinement.Sim.T4

/-- `mul`/`imul` (one operand) on the memory operand `[b + ix + e]` at width `w`, address
size 64. -/
def NarrowMulM (o : MOp) (w : Width) (i : Instr) : Prop :=
  ∃ b ix e, i = .regular .W64 w (o.mk (memR b ix e))

section Kraken
variable [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem mulM8_instrEffect :
    (instrEffect k (.regular .W64 .W8 (MOp.mul.mk (memR b ix e))) dat).All P ↔
    (dat.load (addrM k b ix e dat) .W8 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set (.low .rax .W16) (BitVec.ofInt 16
          ((dat.regs.get (.low .rax .W8)).unsigned * v.unsigned))
        status := { cf := (dat.regs.get (.low .rax .W8) * v).unsigned !=
                      (dat.regs.get (.low .rax .W8)).unsigned * v.unsigned,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W8) * v).unsigned !=
                      (dat.regs.get (.low .rax .W8)).unsigned * v.unsigned } },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem imulM8_instrEffect :
    (instrEffect k (.regular .W64 .W8 (MOp.imul.mk (memR b ix e))) dat).All P ↔
    (dat.load (addrM k b ix e dat) .W8 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set (.low .rax .W16) (BitVec.ofInt 16
          ((dat.regs.get (.low .rax .W8)).toInt * v.toInt))
        status := { cf := (dat.regs.get (.low .rax .W8)).toInt * v.toInt !=
                      (BitVec.ofInt 8 ((dat.regs.get (.low .rax .W8)).toInt * v.toInt)).toInt,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W8)).toInt * v.toInt !=
                      (BitVec.ofInt 8 ((dat.regs.get (.low .rax .W8)).toInt * v.toInt)).toInt } },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem mulM16_instrEffect :
    (instrEffect k (.regular .W64 .W16 (MOp.mul.mk (memR b ix e))) dat).All P ↔
    (dat.load (addrM k b ix e dat) .W16 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := (d'.regs.set (.low .rax .W16) (dat.regs.get (.low .rax .W16) * v)).set
          (.low .rdx .W16) (BitVec.ofInt 16
            (((dat.regs.get (.low .rax .W16)).unsigned * v.unsigned) >>> 16))
        status := { cf := (dat.regs.get (.low .rax .W16) * v).unsigned !=
                      (dat.regs.get (.low .rax .W16)).unsigned * v.unsigned,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W16) * v).unsigned !=
                      (dat.regs.get (.low .rax .W16)).unsigned * v.unsigned } },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem imulM16_instrEffect :
    (instrEffect k (.regular .W64 .W16 (MOp.imul.mk (memR b ix e))) dat).All P ↔
    (dat.load (addrM k b ix e dat) .W16 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := (d'.regs.set (.low .rax .W16) ((BitVec.ofInt 32
            ((dat.regs.get (.low .rax .W16)).toInt * v.toInt)).take 16)).set
          (.low .rdx .W16) (((BitVec.ofInt 32 ((dat.regs.get (.low .rax .W16)).toInt *
            v.toInt)).drop 16).setWidth 16)
        status := { cf := (dat.regs.get (.low .rax .W16)).toInt * v.toInt !=
                      (BitVec.ofInt 16 ((dat.regs.get (.low .rax .W16)).toInt * v.toInt)).toInt,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (dat.regs.get (.low .rax .W16)).toInt * v.toInt !=
                      (BitVec.ofInt 16 ((dat.regs.get (.low .rax .W16)).toInt *
                        v.toInt)).toInt } },
       nextPc k⟩)).All P :=
  Iff.rfl

end Kraken

variable [SailChoice] in
theorem disp_mulS {pf : BitVec 52} {rex op modrm sib : BitVec 8}
    (hop : op = 0xF6#8 ∨ op = 0xF7#8) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 4#3) (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_mul .Mode_64bit sr tr pf rex op modrm sib := by
  rcases hop with rfl | rfl
  · rw [dispatch_F6_raw]; exact grp3_mul _ _ _ _ _ _ _ _ hlck hreg
  · rw [dispatch_F7_raw]; exact grp3_mul _ _ _ _ _ _ _ _ hlck hreg

variable [SailChoice] in
theorem disp_imulS {pf : BitVec 52} {rex op modrm sib : BitVec 8}
    (hop : op = 0xF6#8 ∨ op = 0xF7#8) (hlck : _get_prefixes_lck pf = 0)
    (hreg : _get_modr_m_reg modrm = 5#3) (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex op modrm sib =
      x86_imul_op_en_m .Mode_64bit sr tr pf rex op modrm sib := by
  rcases hop with rfl | rfl
  · rw [dispatch_F6_raw]; exact grp3_imul1 _ _ _ _ _ _ _ _ hlck hreg
  · rw [dispatch_F7_raw]; exact grp3_imul1 _ _ _ _ _ _ _ _ hlck hreg

theorem zx_mem_n {m : Nat} (hm : m ≤ 64) (x : BitVec m) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend x 256) 512) 64 =
      x.setWidth 64 := zx_mem64 hm x

theorem instrSim_nmulM8 (o : MOp) : InstrSimFor Enc.enc (NarrowMulM o .W8) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := []) (W := false)
    (opc := [0xf6]) (rc := Enc.digit o.digit) (tl := [])
    (by cases o <;> simp only [MOp.mk, MOp.digit, Enc.encodeAt, Enc.operationForms, Enc.unaryOp,
      Enc.opsz, Enc.rmMod] <;> rfl) hbs
  change AShape _ _ ([] ++ rx ++ [0xf6]) o.digit b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hw8 : Narrow .W8 := .inl rfl
  have hsz := mul_size hw8 hW hopr
  have hax := (ncorr_low8 .rax (idx := 0x0#4) (rex := rxv rx) rfl (.inr (by decide))).read σ
    s.data.regs (hA _)
  have hc16 := ncorr_16 .rax (idx := 0x0#4) (rex := rxv rx) rfl
  have hlog1 : ∀ v, (gprSet σ.regs .rax v).get? .log_register_writes = some false := fun v => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  cases o
  · rw [mulM8_instrEffect] at hstep
    obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
    simp only [addrM, nextPc] at hl1 hstep
    rw [← hlen] at hl1 hstep
    obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
    have hcw0 := hcw 0 (by omega)
    have hmb0 := hmb 0 (by omega)
    simp only [BitVec.add_zero] at hcw0 hmb0
    rw [krNMulRes8, krNMulCf8] at hstep
    have hwr := hc16.write σ s.data.regs
      ((BitVec.ofNat 16 ((s.data.regs.get (.low .rax .W8)).toNat *
        (BitVec.ofInt 8 (Int.ofBytes bs1)).toNat)).setWidth 64) hlog (hA _)
    rw [bits_wsz16] at hwr
    obtain ⟨p, a, z, sg, cs, hexec⟩ := nmul8m_exec_run M n hn (by omega)
      (fun j hj => hcan j (by omega)) hseg hadr hsz (disp_mulS (.inl rfl) hlck hreg) hax
      (fun seg hs => operand_mem_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
        (rme_size1_run hm hrip hcw0 (fun j => (bs1[j]?.getD 0).toBitVec) hmb0 seg hs _ _ _))
      (by rw [zx_mem_n (by decide), rbAccN_ofBytes]) hwr
      (by rw [rflags_gprSet]; exact hf) (hlog1 _)
    have hrun := hfde.trans hexec
    rw [← hl', ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR .rax hf _ _ _ _ _ _ cs hrun hQ
      (set_narrow (w := .W16) (.inr rfl) s.data.regs (.low .rax .W16) _) rfl
      rfl rfl rfl (by simp [hlen, ← hpc]) hC.1
  · rw [imulM8_instrEffect] at hstep
    obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
    simp only [addrM, nextPc] at hl1 hstep
    rw [← hlen] at hl1 hstep
    obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
    have hcw0 := hcw 0 (by omega)
    have hmb0 := hmb 0 (by omega)
    simp only [BitVec.add_zero] at hcw0 hmb0
    rw [krNImulRes8, krNImulCf8] at hstep
    have hwr := hc16.write σ s.data.regs
      ((BitVec.ofInt 16 ((s.data.regs.get (.low .rax .W8)).toInt *
        (BitVec.ofInt 8 (Int.ofBytes bs1)).toInt)).setWidth 64) hlog (hA _)
    rw [bits_wsz16] at hwr
    obtain ⟨p, a, z, sg, cs, hexec⟩ := nimul8m_exec_run M n hn (by omega)
      (fun j hj => hcan j (by omega)) hseg hadr hsz (disp_imulS (.inl rfl) hlck hreg) hax
      (fun seg hs => operand_mem_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
        (rme_size1_run hm hrip hcw0 (fun j => (bs1[j]?.getD 0).toBitVec) hmb0 seg hs _ _ _))
      (by rw [zx_mem_n (by decide), rbAccN_ofBytes]) hwr
      (by rw [rflags_gprSet]; exact hf) (hlog1 _)
    have hrun := hfde.trans hexec
    rw [← hl', ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR .rax hf _ _ _ _ _ _ cs hrun hQ
      (set_narrow (w := .W16) (.inr rfl) s.data.regs (.low .rax .W16) _) rfl
      rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_nmulM16 (o : MOp) : InstrSimFor Enc.enc (NarrowMulM o .W16) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := [0x66]) (W := false)
    (opc := [0xf7]) (rc := Enc.digit o.digit) (tl := [])
    (by cases o <;> simp only [MOp.mk, MOp.digit, Enc.encodeAt, Enc.operationForms, Enc.unaryOp,
      Enc.opsz, Enc.rmMod] <;> rfl) hbs
  change AShape _ _ ([0x66] ++ rx ++ [0xf7]) o.digit b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  obtain ⟨f, hf, -⟩ := hR.flags
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hw16 : Narrow .W16 := .inr rfl
  have hsz := mul_size hw16 hW hopr
  have hca := ncorr_16 .rax (idx := 0x0#4) (rex := rxv rx) rfl
  have hcd := ncorr_16 .rdx (idx := 0x2#4) (rex := rxv rx) rfl
  have hax := hca.read σ s.data.regs (hA _)
  have hlog1 : ∀ v, (gprSet σ.regs .rax v).get? .log_register_writes = some false := fun v => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  have hold1 : ∀ v, gprGet? (gprSet σ.regs .rax v) .rdx = some (s.data.regs.get64 .rdx) :=
    fun v => by rw [gprGet?_gprSet_ne _ _ (by decide)]; exact hA _
  have hf2 : ∀ v1 v2, (gprSet (gprSet σ.regs .rax v1) .rdx v2).get? .rflags = some f :=
    fun v1 v2 => by rw [rflags_gprSet, rflags_gprSet]; exact hf
  have hlog2 : ∀ v1 v2, (gprSet (gprSet σ.regs .rax v1) .rdx v2).get? .log_register_writes =
      some false := fun v1 v2 => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog1 _
  cases o
  · rw [mulM16_instrEffect] at hstep
    obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
    simp only [addrM, nextPc] at hl1 hstep
    rw [← hlen] at hl1 hstep
    obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
    have hcw0 := hcw 0 (by omega)
    have hmb0 := hmb 0 (by omega)
    simp only [BitVec.add_zero] at hcw0 hmb0
    rw [krNMulCf16] at hstep
    generalize hy : BitVec.ofInt 16 (Int.ofBytes bs1) = y at hstep
    have hwr1 := hca.write σ s.data.regs
      ((s.data.regs.get (.low .rax .W16) * y).setWidth 64) hlog (hA _)
    have hwr2 := hcd.write { σ with regs := gprSet σ.regs .rax (nmerge s.data.regs (.low .rax .W16)
        (((s.data.regs.get (.low .rax .W16) * y).setWidth 64).setWidth 16)) }
      s.data.regs ((BitVec.ofNat 16 ((s.data.regs.get (.low .rax .W16)).toNat *
        y.toNat / 2 ^ 16)).setWidth 64) (hlog1 _) (hold1 _)
    obtain ⟨p, a, z, sg, cs, hexec⟩ := nmul16m_exec_run M n hn (by omega)
      (fun j hj => hcan j (by omega)) hseg hadr hsz (disp_mulS (.inr rfl) hlck hreg) hax
      (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
        (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
          (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
      (by rw [zx_mem_n (by decide), rbAccN_ofBytes, ← hy]) hwr1 hwr2 (hf2 _ _) (hlog2 _ _)
    have hrun := hfde.trans hexec
    rw [← hl', ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ
      (by rw [set2_narrow, ← krNMulLo16, ← krNMulHi16]) rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  · rw [imulM16_instrEffect] at hstep
    obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
    simp only [addrM, nextPc] at hl1 hstep
    rw [← hlen] at hl1 hstep
    obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
    have hcw0 := hcw 0 (by omega)
    have hmb0 := hmb 0 (by omega)
    simp only [BitVec.add_zero] at hcw0 hmb0
    rw [krNImulCf16] at hstep
    generalize hy : BitVec.ofInt 16 (Int.ofBytes bs1) = y at hstep
    have hwr1 := hca.write σ s.data.regs
      ((s.data.regs.get (.low .rax .W16) * y).setWidth 64) hlog (hA _)
    have hwr2 := hcd.write { σ with regs := gprSet σ.regs .rax (nmerge s.data.regs (.low .rax .W16)
        (((s.data.regs.get (.low .rax .W16) * y).setWidth 64).setWidth 16)) }
      s.data.regs ((imulHi16 (s.data.regs.get (.low .rax .W16)) y).setWidth 64)
      (hlog1 _) (hold1 _)
    obtain ⟨p, a, z, sg, cs, hexec⟩ := nimul16m_exec_run M n hn (by omega)
      (fun j hj => hcan j (by omega)) hseg hadr hsz (disp_imulS (.inr rfl) hlck hreg) hax
      (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
        (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
          (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
      (by rw [zx_mem_n (by decide), rbAccN_ofBytes, ← hy]) hwr1 hwr2 (hf2 _ _) (hlog2 _ _)
    have hrun := hfde.trans hexec
    rw [← hl', ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a, ← bool_to_bits_getLsbD z,
      ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr2_flags_rip hR .rax .rdx hf _ _ _ _ _ _ cs hrun hQ
      (by rw [set2_narrow, ← krNImulLo16, ← krNImulHi16]) rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.T4
