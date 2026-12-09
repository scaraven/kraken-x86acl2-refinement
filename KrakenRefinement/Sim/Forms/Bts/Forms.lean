import KrakenRefinement.Sim.Forms.Bt.Forms
import KrakenRefinement.Model.Forms.Bts.Exec

/-!
# Stage S3 (`Bts`): `bts`, `btc` on `r64|r32`, offset a register or an imm8

`BtsRR64`, `BtsRR32`, `BtcRR64`, `BtcRR32`: a register base and a register offset of the same
width (`[REX] 0F AB /r`, `[REX] 0F BB /r`); `BtsRI64`, `BtsRI32`, `BtcRI64`, `BtcRI32`: an imm8
offset (`[REX] 0F BA /5 ib`, `/7 ib`). Every base and offset register, every imm8 the encoder
admits, every address-size tag. Kraken (`Sem:914-927` for `btc`, `Sem:961-967` for `bts`) sets CF
to bit `offset mod width` of the base, keeps ZF, leaves PF AF SF OF undefined (∀), and writes the
base with that bit set (`bts`) or complemented (`btc`), zero-extended at width 32. The model
(`Model/Forms/Bts/Exec.lean`, under lean-sail main, I-8 fixed) does the same and draws PF AF SF
OF; the simulated Kraken outcome takes the model's four bits. For `btc` Kraken reads an imm8
offset as the operand-width truncation of the constant, which modulo the width is `immBit`
(`immBit_trunc`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Bt
open KrakenRefinement.Model.Bts
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Bt

namespace KrakenRefinement.Sim.Bts

section Kraken
variable [Host] (k : Nat) (aw : Width) (b r : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's `btc` reads an immediate offset as the operand-width truncation of the constant;
modulo a width dividing 256 and `2 ^ m` that is `immBit`. -/
theorem immBit_trunc (n m : Nat) (hn : n ∣ 256) (hm : n ∣ 2 ^ m) :
    immBit k e n = ((e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩
      ).toBitVec.truncate m).toNat % n := by
  simp only [immBit, BitVec.truncate, BitVec.toNat_setWidth]
  rw [show (256 : Nat) = 2 ^ 8 from rfl] at hn
  rw [Nat.mod_mod_of_dvd _ hn, Nat.mod_mod_of_dvd _ hm]

theorem btsRR64_instrEffect :
    (instrEffect k (.regular aw .W64 (.bts (.low b .W64) (.reg (.low r .W64)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD ((dat.regs.get64 r).toNat % 64),
          zf := dat.status.zf },
        regs := dat.regs.set64 b (dat.regs.get64 b ||| 1#64 <<< ((dat.regs.get64 r).toNat % 64)) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem btsRR32_instrEffect :
    (instrEffect k (.regular aw .W32 (.bts (.low b .W32) (.reg (.low r .W32)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 32).toNat % 32),
          zf := dat.status.zf },
        regs := dat.regs.set64 b (((dat.regs.get64 b).setWidth 32 ||| 1#32 <<< (((dat.regs.get64 r).setWidth 32).toNat % 32)).setWidth 64) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : (dat.regs.get (.low b .W32)).getLsbD ((dat.regs.get (.low r .W32)).toNat % 32) =
      (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 32).toNat % 32) := by
    rw [get_low32, get_low32, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf, ← get_low32, ← get_low32]
  exact Iff.rfl

theorem btsRI64_instrEffect :
    (instrEffect k (.regular aw .W64 (.bts (.low b .W64) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (immBit k e 64),
          zf := dat.status.zf },
        regs := dat.regs.set64 b (dat.regs.get64 b ||| 1#64 <<< (immBit k e 64)) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem btsRI32_instrEffect :
    (instrEffect k (.regular aw .W32 (.bts (.low b .W32) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (immBit k e 32),
          zf := dat.status.zf },
        regs := dat.regs.set64 b (((dat.regs.get64 b).setWidth 32 ||| 1#32 <<< (immBit k e 32)).setWidth 64) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : ∀ n, (dat.regs.get (.low b .W32)).getLsbD (n % 32) =
      (dat.regs.get64 b).getLsbD (n % 32) := fun n => by
    rw [get_low32, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf, ← get_low32]
  exact Iff.rfl

theorem btcRR64_instrEffect :
    (instrEffect k (.regular aw .W64 (.btc (.reg (.low b .W64)) (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD ((dat.regs.get64 r).toNat % 64),
          zf := dat.status.zf },
        regs := dat.regs.set64 b (dat.regs.get64 b ^^^ 1#64 <<< ((dat.regs.get64 r).toNat % 64)) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem btcRR32_instrEffect :
    (instrEffect k (.regular aw .W32 (.btc (.reg (.low b .W32)) (.regOrMem (.reg (.low r .W32))))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 32).toNat % 32),
          zf := dat.status.zf },
        regs := dat.regs.set64 b (((dat.regs.get64 b).setWidth 32 ^^^ 1#32 <<< (((dat.regs.get64 r).setWidth 32).toNat % 32)).setWidth 64) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : (dat.regs.get (.low b .W32)).getLsbD ((dat.regs.get (.low r .W32)).toNat % 32) =
      (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 32).toNat % 32) := by
    rw [get_low32, get_low32, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf, ← get_low32, ← get_low32]
  exact Iff.rfl

theorem btcRI64_instrEffect :
    (instrEffect k (.regular aw .W64 (.btc (.reg (.low b .W64)) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (immBit k e 64),
          zf := dat.status.zf },
        regs := dat.regs.set64 b (dat.regs.get64 b ^^^ 1#64 <<< (immBit k e 64)) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [immBit_trunc k e 64 64 (by decide) (by decide), ← get_low64]
  exact Iff.rfl

theorem btcRI32_instrEffect :
    (instrEffect k (.regular aw .W32 (.btc (.reg (.low b .W32)) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (immBit k e 32),
          zf := dat.status.zf },
        regs := dat.regs.set64 b (((dat.regs.get64 b).setWidth 32 ^^^ 1#32 <<< (immBit k e 32)).setWidth 64) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : ∀ n, (dat.regs.get (.low b .W32)).getLsbD (n % 32) =
      (dat.regs.get64 b).getLsbD (n % 32) := fun n => by
    rw [get_low32, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [immBit_trunc k e 32 32 (by decide) (by decide)]
  rw [← hcf, ← get_low32]
  exact Iff.rfl

end Kraken

/-! ## The eight forms -/

/-- `bts r64, r64`. -/
def BtsRR64 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W64 (.bts (.low b .W64) (.reg (.low r .W64)))

/-- `bts r32, r32`. -/
def BtsRR32 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W32 (.bts (.low b .W32) (.reg (.low r .W32)))

/-- `bts r64, imm8`. -/
def BtsRI64 (i : Instr) : Prop := ∃ aw b e, i = .regular aw .W64 (.bts (.low b .W64) (.imm e))

/-- `bts r32, imm8`. -/
def BtsRI32 (i : Instr) : Prop := ∃ aw b e, i = .regular aw .W32 (.bts (.low b .W32) (.imm e))

/-- `btc r64, r64`. -/
def BtcRR64 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W64 (.btc (.reg (.low b .W64)) (.regOrMem (.reg (.low r .W64))))

/-- `btc r32, r32`. -/
def BtcRR32 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W32 (.btc (.reg (.low b .W32)) (.regOrMem (.reg (.low r .W32))))

/-- `btc r64, imm8`. -/
def BtcRI64 (i : Instr) : Prop :=
  ∃ aw b e, i = .regular aw .W64 (.btc (.reg (.low b .W64)) (.imm e))

/-- `btc r32, imm8`. -/
def BtcRI32 (i : Instr) : Prop :=
  ∃ aw b e, i = .regular aw .W32 (.btc (.reg (.low b .W32)) (.imm e))

section Dispatch
variable [SailChoice]

theorem dispatch_bts_ab {pm sr tr pn mp rex modrm sib} (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex 0xAB#8 modrm sib).run σ =
      (x86_bts_0f_ab pm sr tr (pfOf 0x0F#8 pn) rex 0xAB#8 modrm sib).run σ := by
  rw [dispatch_AB, pfOf_lck]; simp

theorem dispatch_btc_bb {pm sr tr pn mp rex modrm sib} (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex 0xBB#8 modrm sib).run σ =
      (x86_btc_0f_bb pm sr tr (pfOf 0x0F#8 pn) rex 0xBB#8 modrm sib).run σ := by
  rw [dispatch_BB, pfOf_lck]; simp

theorem dispatch_bts_ba {pm sr tr pn mp rex modrm sib} (hreg : _get_modr_m_reg modrm = 5#3)
    (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex 0xBA#8 modrm sib).run σ =
      (x86_bt_bts_btr_btc_0f_ba pm sr tr (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ := by
  rw [dispatch_BA5 (pfOf_lck _ _) hreg]

theorem dispatch_btc_ba {pm sr tr pn mp rex modrm sib} (hreg : _get_modr_m_reg modrm = 7#3)
    (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex 0xBA#8 modrm sib).run σ =
      (x86_bt_bts_btr_btc_0f_ba pm sr tr (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ := by
  rw [dispatch_BA7 (pfOf_lck _ _) hreg]

end Dispatch

set_option hygiene false in
/-- The register-offset proof at one width and operation: `W` is REX.W, `w` the width, `opc` the
second opcode byte, `eff` the Kraken effect lemma, `ex` the model's exec lemma, `dsp` the
dispatch lemma. -/
local macro "bts_rr_sim" W:term:max w:term:max opc:term:max eff:ident ex:ident dsp:ident :
    tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, b, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := []) (W := $W) (opc := [0x0f, $opc])
    (rc := Enc.regCode (.low r $w)) (r := Reg.low b $w)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.btcOp, Enc.btOp, Enc.opsz]; rfl) hbs
  change bs = [] ++ rx ++ [0x0f, $opc] ++ [Enc.modrm 3 (Enc.regNum r) (Enc.regNum b)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum r) (Enc.regNum b) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M := by rw [hbs']; simp; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), $opc]).length)]? =
      some (Enc.modrm 3 (Enc.regNum r) (Enc.regNum b)).toBitVec := by
    have := hbytes (rx.length + 2) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx ⟨_, hbs'⟩ hbytes 0 (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hbi := regIdx_bit (k := 0#2) b hB
  have hri := regIdx_bit (k := 2#2) r hRb
  obtain ⟨p, a, sg, o, cs, hexec⟩ := $ex:ident (sib := 0#8) hm M (by omega)
    (fun j hj => hcan j (by omega)) pn hW hmd3 hf (by rw [hrm, hbi.1]; exact hR.regs.1 b)
    (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun := hfde.trans (($dsp σ).trans hexec)
  simp only [btsPost, btFlags_eq, hrm, hbi.1] at hrun
  rw [hfz, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o, ← hl'] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR b hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1))

set_option hygiene false in
/-- The imm8-offset proof (`0F BA /d ib`) at one width `n` (64 or 32) and digit `d`; arguments
as `bts_rr_sim`. -/
local macro "bts_ri_sim" W:term:max w:term:max n:term:max d:term:max eff:ident ex:ident
    dsp:ident : tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr_imm8 (pre := []) (W := $W) (opc := [0x0f, 0xba])
    (rc := Enc.digit $d) (r := Reg.low b $w) (e := e)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.btcOp, Enc.btOp, Enc.opsz]; rfl) hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hbs'
  change bs = [] ++ rx ++ [0x0f, 0xba] ++ [Enc.modrm 3 $d (Enc.regNum b)] ++ Enc.leBytes v 1
    at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, -, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 $d (Enc.regNum b) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M + 1 := by rw [hbs']; simp [Enc.leBytes]; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), 0xba]).length)]? =
      some (Enc.modrm 3 $d (Enc.regNum b)).toBitVec := by
    have := hbytes (rx.length + 2) (by rw [hbs']; simp [Enc.leBytes])
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 M)]? =
      some (BitVec.ofInt 8 v) := by
    have := hbytes M (by omega)
    rw [this, ← leBytes_one]
    congr 2
    simp [hbs', hM, Enc.leBytes]
  obtain ⟨pn, hfde⟩ := decode_two hm hrip hrx
    ⟨[Enc.modrm 3 $d (Enc.regNum b)] ++ Enc.leBytes v 1, by rw [hbs']; simp⟩ hbytes 0
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hbi := regIdx_bit (k := 0#2) b hB
  have hregd : _get_modr_m_reg (Enc.modrm 3 $d (Enc.regNum b)).toBitVec = BitVec.ofNat 3 $d := hreg
  obtain ⟨p, a, sg, o, cs, hexec⟩ := $ex:ident (sib := 0#8) hm hrip M (by omega)
    (fun j hj => hcan j (by omega)) pn hW hmd3 hregd hib hf
    (by rw [hrm, hbi.1]; exact hR.regs.1 b)
  have hrun := hfde.trans (($dsp hregd σ).trans hexec)
  have hbit : (BitVec.ofInt 8 v).toNat % $n = immBit k e $n := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt, hlen]
    rfl
  simp only [btsPost, btFlags_eq, hbit, hrm, hbi.1] at hrun
  rw [hfz, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o, ← hl'] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR b hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1))

theorem instrSim_btsRR64 : InstrSimFor Enc.enc BtsRR64 := by
  bts_rr_sim true .W64 0xab btsRR64_instrEffect bts_ab_exec_run dispatch_bts_ab

theorem instrSim_btsRR32 : InstrSimFor Enc.enc BtsRR32 := by
  bts_rr_sim false .W32 0xab btsRR32_instrEffect bts32_ab_exec_run dispatch_bts_ab

theorem instrSim_btcRR64 : InstrSimFor Enc.enc BtcRR64 := by
  bts_rr_sim true .W64 0xbb btcRR64_instrEffect btc_bb_exec_run dispatch_btc_bb

theorem instrSim_btcRR32 : InstrSimFor Enc.enc BtcRR32 := by
  bts_rr_sim false .W32 0xbb btcRR32_instrEffect btc32_bb_exec_run dispatch_btc_bb

theorem instrSim_btsRI64 : InstrSimFor Enc.enc BtsRI64 := by
  bts_ri_sim true .W64 64 5 btsRI64_instrEffect bts_ba_exec_run dispatch_bts_ba

theorem instrSim_btsRI32 : InstrSimFor Enc.enc BtsRI32 := by
  bts_ri_sim false .W32 32 5 btsRI32_instrEffect bts32_ba_exec_run dispatch_bts_ba

theorem instrSim_btcRI64 : InstrSimFor Enc.enc BtcRI64 := by
  bts_ri_sim true .W64 64 7 btcRI64_instrEffect btc_ba_exec_run dispatch_btc_ba

theorem instrSim_btcRI32 : InstrSimFor Enc.enc BtcRI32 := by
  bts_ri_sim false .W32 32 7 btcRI32_instrEffect btc32_ba_exec_run dispatch_btc_ba

end KrakenRefinement.Sim.Bts
