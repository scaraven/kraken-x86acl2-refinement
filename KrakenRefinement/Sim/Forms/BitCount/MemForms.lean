import KrakenRefinement.Sim.Forms.BitCount.MemDecode

/-!
# Stage S1 (`BitCount`): `tzcnt`, `lzcnt`, `popcnt`, `bsr` with a memory source

`pre [REX] 0F BC|BD|B8 /r` with a memory `rm` operand `[b + e]` or `[b + x*s + e]` at address
size 64 (`krAddrIx`), destination a register of the operand size (64, 32 or 16 bits), every
destination, base, index, scale and displacement and every hint.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Sse
open KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.BitCount
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.BitCount

/-! ## The predicates -/

/-- `tzcnt r64, [b + ix + e]`. -/
def TzcntRM64 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W64 (.tzcnt (.low d .W64) (.mem ⟨some (.reg b), ix, e⟩))

/-- `lzcnt r64, [b + ix + e]`. -/
def LzcntRM64 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W64 (.lzcnt (.low d .W64) (.mem ⟨some (.reg b), ix, e⟩))

/-- `popcnt r64, [b + ix + e]`. -/
def PopcntRM64 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W64 (.popcnt (.low d .W64) (.mem ⟨some (.reg b), ix, e⟩))

/-- `bsr r64, [b + ix + e]`. -/
def BsrRM64 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W64 (.bsr (.low d .W64) (.mem ⟨some (.reg b), ix, e⟩))

/-- `tzcnt r32, [b + ix + e]`. -/
def TzcntRM32 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.tzcnt (.low d .W32) (.mem ⟨some (.reg b), ix, e⟩))

/-- `lzcnt r32, [b + ix + e]`. -/
def LzcntRM32 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.lzcnt (.low d .W32) (.mem ⟨some (.reg b), ix, e⟩))

/-- `popcnt r32, [b + ix + e]`. -/
def PopcntRM32 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.popcnt (.low d .W32) (.mem ⟨some (.reg b), ix, e⟩))

/-- `bsr r32, [b + ix + e]`. -/
def BsrRM32 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.bsr (.low d .W32) (.mem ⟨some (.reg b), ix, e⟩))

/-- `tzcnt r16, [b + ix + e]`. -/
def TzcntRM16 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W16 (.tzcnt (.low d .W16) (.mem ⟨some (.reg b), ix, e⟩))

/-- `lzcnt r16, [b + ix + e]`. -/
def LzcntRM16 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W16 (.lzcnt (.low d .W16) (.mem ⟨some (.reg b), ix, e⟩))

/-- `popcnt r16, [b + ix + e]`. -/
def PopcntRM16 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W16 (.popcnt (.low d .W16) (.mem ⟨some (.reg b), ix, e⟩))

/-- `bsr r16, [b + ix + e]`. -/
def BsrRM16 (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W16 (.bsr (.low d .W16) (.mem ⟨some (.reg b), ix, e⟩))

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem tzcntM64_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.tzcnt (.low d .W64) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set64 d a.ctz
        status := { st with cf := a == 0, zf := a.ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem lzcntM64_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.lzcnt (.low d .W64) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set64 d a.clz
        status := { st with cf := a == 0, zf := a.clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem popcntM64_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.popcnt (.low d .W64) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set64 d a.cpop
        status := ⟨false, false, false, a == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem bsrM64_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.bsr (.low d .W64) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ (if a == 0 then d' else { d' with
          regs := d'.regs.set64 d (BitVec.ofNat 64 (64 - 1) - a.clz) }) with
        status := { st with zf := a == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem tzcntM32_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.tzcnt (.low d .W32) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set64 d ((a.ctz).setWidth 64)
        status := { st with cf := a == 0, zf := a.ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem lzcntM32_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.lzcnt (.low d .W32) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set64 d ((a.clz).setWidth 64)
        status := { st with cf := a == 0, zf := a.clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem popcntM32_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.popcnt (.low d .W32) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set64 d ((a.cpop).setWidth 64)
        status := ⟨false, false, false, a == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem bsrM32_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.bsr (.low d .W32) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W32
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ (if a == 0 then d' else { d' with
          regs := d'.regs.set64 d ((BitVec.ofNat 32 (32 - 1) - a.clz).setWidth 64) }) with
        status := { st with zf := a == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem tzcntM16_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.tzcnt (.low d .W16) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set (.low d .W16) a.ctz
        status := { st with cf := a == 0, zf := a.ctz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem lzcntM16_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.lzcnt (.low d .W16) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ d' with
        regs := d'.regs.set (.low d .W16) a.clz
        status := { st with cf := a == 0, zf := a.clz == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem popcntM16_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.popcnt (.low d .W16) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun a d' => .done ⟨{ d' with
        regs := d'.regs.set (.low d .W16) a.cpop
        status := ⟨false, false, false, a == 0, false, false⟩ },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem bsrM16_instrEffect :
    (instrEffect k (.regular .W64 .W16 (.bsr (.low d .W16) (.mem ⟨some (.reg b), ix, e⟩)))
      dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun a d' => undefined fun st : StatusFlags => .done ⟨{ (if a == 0 then d' else { d' with
          regs := d'.regs.set (.low d .W16) (BitVec.ofNat 16 (16 - 1) - a.clz) }) with
        status := { st with zf := a == 0 } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Values -/

/-- The memory operand read, with the model's bytes as Kraken's loaded value. -/
theorem operand_mem_bytes [SailChoice] {σ : XState} (h : UserMode64 σ) (sz seg : Nat)
    (tr : BitVec 48) {rex modrm sib : BitVec 8} (hmod3 : _get_modr_m_mod modrm ≠ 3#2)
    {ea : BitVec 64} {n : Nat}
    (hea : (x86_effective_addr .Mode_64bit false tr rex (_get_modr_m_r_m modrm)
      (_get_modr_m_mod modrm) sib 0#3).run σ = .ok (ea, (n : Int)) σ) (hsz : sz ≤ 8)
    {bs1 : List UInt8}
    (hr : (rme_size .Mode_64bit sz ea seg ":R" false { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc sz (fun j => (bs1[j]?.getD 0).toBitVec) sz) 256) σ) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 sz true false seg false tr rex
      (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib 0#3).run σ =
      .ok (Sail.BitVec.zeroExtend ((BitVec.ofInt (8 * sz) (Int.ofBytes bs1)).setWidth 64) 512,
        (n : Int), ea) σ := by
  have e : ∀ y : BitVec (8 * sz), Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend y 256) 512 =
      Sail.BitVec.zeroExtend (y.setWidth 64) 512 := fun y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Sail.BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8 * sz
    · have h1 : i < 256 := by omega
      have h2 : i < 64 := by omega
      simp [h1, h2, hi]
    · simp [BitVec.getLsbD_of_ge y i (by omega)]
  rw [operand_mem_run h sz seg true tr hmod3 hea hr, rbAccN_ofBytes, e]

theorem toNat_setWidth64 {m : Nat} (y : BitVec m) (hm : m ≤ 64) :
    (y.setWidth 64).toNat = y.toNat := by
  have := y.isLt
  have : 2 ^ m ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hm
  simp [BitVec.toNat_setWidth]; omega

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
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := $pre) (W := $W)
    (opc := [0x0f, $opc]) (rc := Enc.regCode (.low d $w)) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.bitCountOp, Enc.opsz, Enc.rmMod]; rfl) hbs
  change AShape _ _ ($pre ++ rx ++ [0x0f, $opc]) (Enc.regNum d) b ix e T bs at hsh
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
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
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
    operand_mem_bytes hm $sz seg _ hmod3 (hea M (by simp at hM ⊢; omega)) (by decide)
      ($rme:ident hm hrip (fun j hj => hcw j (by omega)) (fun j => (bs1[j]?.getD 0).toBitVec) hmb
        seg hs ..)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hdst : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum d) (rmB b ix)).toBitVec) (rxv rx) 2#2)) =
      some (s.data.regs.get64 d) := by
    rw [hreg, hri.1]; exact hR.regs.1 d))

theorem instrSim_tzcntRM64 : InstrSimFor Enc.enc TzcntRM64 := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) true .W64 0xbc tzcntM64_instrEffect load64_all 8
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

theorem instrSim_lzcntRM64 : InstrSimFor Enc.enc LzcntRM64 := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) true .W64 0xbd lzcntM64_instrEffect load64_all 8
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

theorem instrSim_popcntRM64 : InstrSimFor Enc.enc PopcntRM64 := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) true .W64 0xb8 popcntM64_instrEffect load64_all 8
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

theorem instrSim_bsrRM64 : InstrSimFor Enc.enc BsrRM64 := by
  bcm_sim_pre [] (Or.inl rfl) true .W64 0xbd bsrM64_instrEffect load64_all 8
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

theorem instrSim_tzcntRM32 : InstrSimFor Enc.enc TzcntRM32 := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) false .W32 0xbc tzcntM32_instrEffect load32_all 4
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

theorem instrSim_lzcntRM32 : InstrSimFor Enc.enc LzcntRM32 := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) false .W32 0xbd lzcntM32_instrEffect load32_all 4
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

theorem instrSim_popcntRM32 : InstrSimFor Enc.enc PopcntRM32 := by
  bcm_sim_pre [0xf3] (Or.inr (Or.inl rfl)) false .W32 0xb8 popcntM32_instrEffect load32_all 4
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

theorem instrSim_bsrRM32 : InstrSimFor Enc.enc BsrRM32 := by
  bcm_sim_pre [] (Or.inl rfl) false .W32 0xbd bsrM32_instrEffect load32_all 4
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

theorem instrSim_tzcntRM16 : InstrSimFor Enc.enc TzcntRM16 := by
  bcm_sim_pre [0x66, 0xf3] (Or.inr (Or.inr (Or.inr rfl))) false .W16 0xbc tzcntM16_instrEffect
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

theorem instrSim_lzcntRM16 : InstrSimFor Enc.enc LzcntRM16 := by
  bcm_sim_pre [0x66, 0xf3] (Or.inr (Or.inr (Or.inr rfl))) false .W16 0xbd lzcntM16_instrEffect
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

theorem instrSim_popcntRM16 : InstrSimFor Enc.enc PopcntRM16 := by
  bcm_sim_pre [0x66, 0xf3] (Or.inr (Or.inr (Or.inr rfl))) false .W16 0xb8 popcntM16_instrEffect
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

theorem instrSim_bsrRM16 : InstrSimFor Enc.enc BsrRM16 := by
  bcm_sim_pre [0x66] (Or.inr (Or.inr (Or.inl rfl))) false .W16 0xbd bsrM16_instrEffect load16_all 2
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

end KrakenRefinement.Sim.BitCount
