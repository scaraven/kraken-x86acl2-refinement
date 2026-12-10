import KrakenRefinement.Sim.Forms.BitCount.MemForms
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage S7: `tzcnt`, `lzcnt`, `popcnt`, `bsr` with any address-size-64 memory source

The twelve `…RM…Any` predicates: the proofs of the `BitCount` memory forms
(`Sim/Forms/BitCount/MemForms.lean`) with the generic operand lemmas `enc_gshape` and
`operand_any` (`Sim/Lib/AddrAny.lean`) in place of `enc_ashape_ix` and `operand_ix`. They are
disjuncts of the batch `S_addrAny` (review round 1, issue I-70 closed); the guard
`Ext.not_extX_upstream_ops` (`KR/Ext/UpstreamOps.lean`) now keeps out only the bit counts at
8 bits, at address sizes 16 and 8, and at address size 32 with a `rip` base (stage T5 admitted the
other address-size-32 operands, `Sim/Forms/BitCount32.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Sse
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.BitCount
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse
open KrakenRefinement.Sim.BitCount KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny


/-! ## The predicates -/

/-- `tzcnt r64, [m]`. -/
def TzcntRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.tzcnt (.low d .W64) (.mem mA))

/-- `lzcnt r64, [m]`. -/
def LzcntRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.lzcnt (.low d .W64) (.mem mA))

/-- `popcnt r64, [m]`. -/
def PopcntRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.popcnt (.low d .W64) (.mem mA))

/-- `bsr r64, [m]`. -/
def BsrRM64Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W64 (.bsr (.low d .W64) (.mem mA))

/-- `tzcnt r32, [m]`. -/
def TzcntRM32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.tzcnt (.low d .W32) (.mem mA))

/-- `lzcnt r32, [m]`. -/
def LzcntRM32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.lzcnt (.low d .W32) (.mem mA))

/-- `popcnt r32, [m]`. -/
def PopcntRM32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.popcnt (.low d .W32) (.mem mA))

/-- `bsr r32, [m]`. -/
def BsrRM32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.bsr (.low d .W32) (.mem mA))

/-- `tzcnt r16, [m]`. -/
def TzcntRM16Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W16 (.tzcnt (.low d .W16) (.mem mA))

/-- `lzcnt r16, [m]`. -/
def LzcntRM16Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W16 (.lzcnt (.low d .W16) (.mem mA))

/-- `popcnt r16, [m]`. -/
def PopcntRM16Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W16 (.popcnt (.low d .W16) (.mem mA))

/-- `bsr r16, [m]`. -/
def BsrRM16Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W16 (.bsr (.low d .W16) (.mem mA))

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (d : Reg64) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem tzcntM64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.tzcnt (.low d .W64) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set64 d a.ctz
        status := { st with cf := a == 0, zf := a.ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem lzcntM64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.lzcnt (.low d .W64) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set64 d a.clz
        status := { st with cf := a == 0, zf := a.clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem popcntM64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.popcnt (.low d .W64) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set64 d a.cpop
        status := ⟨false, false, false, a == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem bsrM64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.bsr (.low d .W64) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ (if a == 0 then d' else { d' with
          regs := d'.regs.set64 d (BitVec.ofNat 64 (64 - 1) - a.clz) }) with
        status := { st with zf := a == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem tzcntM32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.tzcnt (.low d .W32) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set64 d ((a.ctz).setWidth 64)
        status := { st with cf := a == 0, zf := a.ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem lzcntM32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.lzcnt (.low d .W32) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set64 d ((a.clz).setWidth 64)
        status := { st with cf := a == 0, zf := a.clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem popcntM32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.popcnt (.low d .W32) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set64 d ((a.cpop).setWidth 64)
        status := ⟨false, false, false, a == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem bsrM32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.bsr (.low d .W32) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ (if a == 0 then d' else { d' with
          regs := d'.regs.set64 d ((BitVec.ofNat 32 (32 - 1) - a.clz).setWidth 64) }) with
        status := { st with zf := a == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem tzcntM16Any_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.tzcnt (.low d .W16) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set (.low d .W16) a.ctz
        status := { st with cf := a == 0, zf := a.ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem lzcntM16Any_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.lzcnt (.low d .W16) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set (.low d .W16) a.clz
        status := { st with cf := a == 0, zf := a.clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem popcntM16Any_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.popcnt (.low d .W16) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set (.low d .W16) a.cpop
        status := ⟨false, false, false, a == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem bsrM16Any_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.bsr (.low d .W16) (.mem mA)))
      dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ (if a == 0 then d' else { d' with
          regs := d'.regs.set (.low d .W16) (BitVec.ofNat 16 (16 - 1) - a.clz) }) with
        status := { st with zf := a == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Values -/



/-! ## The forms -/

set_option hygiene false in
/-- The common part of the memory-form proofs: `pre` the mandatory prefix string before the
operand-size prefix, `hpre` that `opsz w ++ pre` is a `PreOk` string, `W` REX.W, `w` the width,
`opc` the opcode byte, `eff` the Kraken effect lemma, `ld` Kraken's load lemma, `sz` the operand
size, `rme` the model's read, `mp` the mandatory prefix. Leaves `hfde` (decode), `hrd` (operand
read), `hs0 ha0 hl0 ho0` (prefix fields), `hl'` (length), `hreg`, `hri`, `hdst`. -/
local macro "bcm_sim_pre" pre:term:max hpre:term:max W:term:max w:term:max opc:term:max
    eff:ident ld:ident sz:num rme:ident mp:term:max : tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := $pre) (W := $W)
    (opc := [0x0f, $opc]) (rc := Enc.regCode (.low d $w)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.bitCountOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change GShape _ _ ($pre ++ rx ++ [0x0f, $opc]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := $ld:ident hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = (List.length ($pre : List UInt8)) + rx.length + 2 + 1 + sN := ⟨_, rfl⟩
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hM
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_mem hm hrip $hpre hrx ⟨t, ht⟩
    hbytes sN (by simp; omega) (fun j hj => hcan j (by simp at hj; omega)) $mp
    (fun n => by revert n; decide) (by decide) hmbm hsib M (by simp at hM ⊢; omega)
  obtain ⟨hs0, ha0, hl0, -, -, ho0⟩ := pfAll_fields $hpre pn
  simp +decide only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, ite_true,
    ite_false] at ho0
  have hrd := fun seg (hs : (seg == 4 || seg == 5) = false) =>
    operand_mem_bytes hm $sz seg _ hmod3 (hea M 0#3 (by simp at hM ⊢; omega) rfl) (by decide)
      ($rme:ident hm hrip (fun j hj => hcw j (by omega)) (fun j => (bs1[j]?.getD 0).toBitVec) hmb
        seg hs ..)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) (rmG mA)).toBitVec) (rxv rx) 2#2)) =
      some (s.data.regs.get64 d) := by
    rw [hreg, hri.1]; exact hR.regs.1 d))

theorem instrSim_tzcntRM64Any : InstrSimFor Enc.enc TzcntRM64Any := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) true .W64 0xbc tzcntM64Any_instrEffect load64_all 8
    rme_size8_run 0xF3#8
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := tzcnt_m64_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW hf (hrd := hrd)
  have hrun := hfde.trans ((dispatch_BC_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_ctz, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq, beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_lzcntRM64Any : InstrSimFor Enc.enc LzcntRM64Any := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) true .W64 0xbd lzcntM64Any_instrEffect load64_all 8
    rme_size8_run 0xF3#8
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := lzcnt_m64_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW hf (hrd := hrd)
  have hrun := hfde.trans ((dispatch_BD_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_clz, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq, beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_popcntRM64Any : InstrSimFor Enc.enc PopcntRM64Any := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) true .W64 0xb8 popcntM64Any_instrEffect load64_all 8
    rme_size8_run 0xF3#8
  have hexec := popcnt_m64_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW hf (hrd := hrd)
  have hrun := hfde.trans ((dispatch_B8_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_cpop', BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf false false false _ false false σ.choiceState hrun hQ rfl rfl
    rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_bsrRM64Any : InstrSimFor Enc.enc BsrRM64Any := by
  bcm_sim_pre [] (Or.inl rfl) true .W64 0xbd bsrM64Any_instrEffect load64_all 8
    rme_size8_run 0x00#8
  by_cases hz : BitVec.ofInt 64 (Int.ofBytes bs1) = 0
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr0_m64_exec_run hm M n hn (by omega)
      (fun j hj => hcan j (by omega)) hs0 ha0 hW hf (hrd := hrd) (by rw [hz]; rfl)
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [← hl'] at hrun
    rw [zcFlags_eq, ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p,
      ← bool_to_bits_getLsbD ac, ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hQ hC
    exact sim_flags_rip hR hf _ _ _ true _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr_m64_exec_run hm M n hn (by omega)
      (fun j hj => hcan j (by omega)) hs0 ha0 hW hf (hrd := hrd) (fun h0 => hz (by
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h0
        rw [toNat_setWidth64 _ (by decide)] at this; simpa using this))
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [← hl'] at hrun
    rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_bsr _ hz, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, zcFlags_eq,
      ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
      ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [show (BitVec.ofInt 64 (Int.ofBytes bs1) == 0) = false by simpa using hz,
      Bool.false_eq_true, ↓reduceIte] at hQ hC
    exact sim_gpr_flags_rip hR d hf _ _ _ false _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1

theorem instrSim_tzcntRM32Any : InstrSimFor Enc.enc TzcntRM32Any := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) false .W32 0xbc tzcntM32Any_instrEffect load32_all 4
    rme_size4_run 0xF3#8
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := tzcnt_m32_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd)
  have hrun := hfde.trans ((dispatch_BC_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_ctz, ofNat_toNat32, zext_beq_zero,
      beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_lzcntRM32Any : InstrSimFor Enc.enc LzcntRM32Any := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) false .W32 0xbd lzcntM32Any_instrEffect load32_all 4
    rme_size4_run 0xF3#8
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := lzcnt_m32_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd)
  have hrun := hfde.trans ((dispatch_BD_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_clz, ofNat_toNat32, zext_beq_zero,
      beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_popcntRM32Any : InstrSimFor Enc.enc PopcntRM32Any := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) false .W32 0xb8 popcntM32Any_instrEffect load32_all 4
    rme_size4_run 0xF3#8
  have hexec := popcnt_m32_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd)
  have hrun := hfde.trans ((dispatch_B8_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_cpop', ofNat_toNat32,
    zext_beq_zero] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf false false false _ false false σ.choiceState hrun hQ rfl rfl
    rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_bsrRM32Any : InstrSimFor Enc.enc BsrRM32Any := by
  bcm_sim_pre [] (Or.inl rfl) false .W32 0xbd bsrM32Any_instrEffect load32_all 4
    rme_size4_run 0x00#8
  by_cases hz : BitVec.ofInt 32 (Int.ofBytes bs1) = 0
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr0_m32_exec_run hm M n hn (by omega)
      (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd) (by rw [hz]; rfl)
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [← hl'] at hrun
    rw [zcFlags_eq, ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p,
      ← bool_to_bits_getLsbD ac, ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hQ hC
    exact sim_flags_rip hR hf _ _ _ true _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr_m32_exec_run hm M n hn (by omega)
      (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd) (fun h0 => hz (by
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h0
        rw [toNat_setWidth64 _ (by decide)] at this; simpa using this))
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [← hl'] at hrun
    rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_bsr _ hz, ofNat_toNat32, zcFlags_eq,
      ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
      ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [show (BitVec.ofInt 32 (Int.ofBytes bs1) == 0) = false by simpa using hz,
      Bool.false_eq_true, ↓reduceIte] at hQ hC
    exact sim_gpr_flags_rip hR d hf _ _ _ false _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1

theorem instrSim_tzcntRM16Any : InstrSimFor Enc.enc TzcntRM16Any := by
  bcm_sim_pre [0x66, 0xf3] (Or.inr (Or.inr (Or.inr rfl))) false .W16 0xbc tzcntM16Any_instrEffect
      load16_all 2
    rme_size2_run 0xF3#8
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := tzcnt_m16_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd) (hold := hdst)
  have hrun := hfde.trans ((dispatch_BC_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_ctz, ofNat_toNat16, zext16_beq_zero,
      beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ (by simp only [set_low16]) rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_lzcntRM16Any : InstrSimFor Enc.enc LzcntRM16Any := by
  bcm_sim_pre [0x66, 0xf3] (Or.inr (Or.inr (Or.inr rfl))) false .W16 0xbd lzcntM16Any_instrEffect
      load16_all 2
    rme_size2_run 0xF3#8
  obtain ⟨p, ac, sg, o, cs, hexec⟩ := lzcnt_m16_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd) (hold := hdst)
  have hrun := hfde.trans ((dispatch_BD_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_clz, ofNat_toNat16, zext16_beq_zero,
      beq_zero_toNat,
    zcFlags_eq, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ (by simp only [set_low16]) rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

theorem instrSim_popcntRM16Any : InstrSimFor Enc.enc PopcntRM16Any := by
  bcm_sim_pre [0x66, 0xf3] (Or.inr (Or.inr (Or.inr rfl))) false .W16 0xb8 popcntM16Any_instrEffect
      load16_all 2
    rme_size2_run 0xF3#8
  have hexec := popcnt_m16_exec_run hm M n hn (by omega)
    (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd) (hold := hdst)
  have hrun := hfde.trans ((dispatch_B8_F3 hl0 σ).trans hexec)
  rw [← hl'] at hrun
  rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_cpop', ofNat_toNat16, zext16_beq_zero]
      at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_flags_rip hR d hf false false false _ false false σ.choiceState hrun hQ (by simp
      only [set_low16]) rfl
    rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_bsrRM16Any : InstrSimFor Enc.enc BsrRM16Any := by
  bcm_sim_pre [0x66] (Or.inr (Or.inr (Or.inl rfl))) false .W16 0xbd bsrM16Any_instrEffect load16_all 2
    rme_size2_run 0x00#8
  by_cases hz : BitVec.ofInt 16 (Int.ofBytes bs1) = 0
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr0_m16_exec_run hm M n hn (by omega)
      (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd) (by rw [hz]; rfl)
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [← hl'] at hrun
    rw [zcFlags_eq, ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p,
      ← bool_to_bits_getLsbD ac, ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hQ hC
    exact sim_flags_rip hR hf _ _ _ true _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  · obtain ⟨c, p, ac, sg, o, cs, hexec⟩ := bsr_m16_exec_run hm M n hn (by omega)
      (fun j hj => hcan j (by omega)) hs0 ha0 hW (hopr := ho0) hf (hrd := hrd) (hold := hdst) (fun
          h0 => hz (by
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h0
        rw [toNat_setWidth64 _ (by decide)] at this; simpa using this))
    have hrun := hfde.trans ((dispatch_BD_none hl0 σ).trans hexec)
    rw [← hl'] at hrun
    rw [hreg, hri.1, toNat_setWidth64 _ (by decide), ← toNat_bsr _ hz, ofNat_toNat16, zcFlags_eq,
      ← bool_to_bits_getLsbD c, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD ac,
      ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o] at hrun
    obtain ⟨hQ, hC⟩ := hstep ⟨c.getLsbD 0, p.getLsbD 0, ac.getLsbD 0, false, sg.getLsbD 0,
      o.getLsbD 0⟩
    simp only [show (BitVec.ofInt 16 (Int.ofBytes bs1) == 0) = false by simpa using hz,
      Bool.false_eq_true, ↓reduceIte] at hQ hC
    exact sim_gpr_flags_rip hR d hf _ _ _ false _ _ cs hrun hQ (by simp only [set_low16]) rfl rfl
        rfl rfl
      (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AddrAny
