import KrakenRefinement.Sim.Forms.Bts.Forms
import KrakenRefinement.Sim.Forms.Sse.Decode
import KrakenRefinement.Sim.Forms.Rot816.Sim
import KrakenRefinement.Model.Forms.Bts.Exec16

/-!
# Stage S3 (`Bts`): `bts`, `btc` on `r16`, offset a register or an imm8

`BtsRR16`, `BtcRR16`: a 16-bit register base and offset (`66 [REX] 0F AB /r`, `66 [REX] 0F BB
/r`); `BtsRI16`, `BtcRI16`: an imm8 offset (`66 [REX] 0F BA /5 ib`, `/7 ib`). Kraken
(`Sem:914-927`, `Sem:961-967`) sets CF to bit `offset mod 16` of the low word, keeps ZF, leaves
PF AF SF OF undefined (∀), and replaces the low word of the base register (`Reg64s.set` at W16,
`replaceLow`); the model (`Model/Forms/Bts/Exec16.lean`) writes the same word through
`mergeLow16` (`Sim.Rot816.mergeLow16_eq`). `decode_66_two` is the fetch and decode of
`66 [REX] 0F op ModRM` (mod = 11) with the prefix vector `pf66`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Bt
open KrakenRefinement.Model.Bts KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.Sse KrakenRefinement.Model.Rot816
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Bt

namespace KrakenRefinement.Sim.Bts

/-! ## Decode of `66 [REX] 0F op ModRM` -/

section Decode
variable [SailChoice]

/-- Fetch and decode of `66 ++ rx ++ [0F, op, ModRM] ++ t` with mod = 11 (`rx` empty or one REX
byte): the prefix vector `pf66 0F n`. -/
theorem decode_66_two {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {rx : List UInt8} {op mb : UInt8} {bs : List UInt8}
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = [0x66] ++ rx ++ [0x0F, op, mb] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ rx.length + 4, Canonical (pc + BitVec.ofNat 64 j))
    (hmod : _get_modr_m_mod mb.toBitVec = 3#2)
    (hmp : ∀ n, two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec (pf66 0x0F#8 n))
      op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) :
    ∃ n, (x86_fetch_decode_execute ()).run σ =
      (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (rx.length + 4)).setWidth 48) (pf66 0x0F#8 n)
        (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec (pf66 0x0F#8 n))
        (rxv rx) op.toBitVec mb.toBitVec 0#8).run σ := by
  obtain ⟨t, rfl⟩ := hbs
  rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hp := pre1_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) (by decide) (by decide)
    exact ⟨1#4, sse_decode_rr h hrip 1 (by omega) (fun k hk => hc k (by simp; omega)) hp
      (pf66_num _ _) (pf66_nxt _ _) (pf66_adr _ _) (by simpa using hb 2 (by simp))
      (by simpa using hb 3 (by simp)) (hmp _) hcr hmod⟩
  · have hp := pre_66_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp))
      (by simpa using hb 2 (by simp)) hy1 hy2 (by decide) (by decide)
    exact ⟨2#4, sse_decode_rr h hrip 2 (by omega) (fun k hk => hc k (by simp; omega)) hp
      (pf66_num _ _) (pf66_nxt _ _) (pf66_adr _ _) (by simpa using hb 3 (by simp))
      (by simpa using hb 4 (by simp)) (hmp _) hcr hmod⟩

theorem dispatch16_bts_ab {pm sr tr n mp rex modrm sib} (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pf66 0x0F#8 n) mp rex 0xAB#8 modrm sib).run σ =
      (x86_bts_0f_ab pm sr tr (pf66 0x0F#8 n) rex 0xAB#8 modrm sib).run σ := by
  rw [dispatch_AB, pf66_lck]; simp

theorem dispatch16_btc_bb {pm sr tr n mp rex modrm sib} (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pf66 0x0F#8 n) mp rex 0xBB#8 modrm sib).run σ =
      (x86_btc_0f_bb pm sr tr (pf66 0x0F#8 n) rex 0xBB#8 modrm sib).run σ := by
  rw [dispatch_BB, pf66_lck]; simp

theorem dispatch16_bts_ba {pm sr tr n mp rex modrm sib} (hreg : _get_modr_m_reg modrm = 5#3)
    (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pf66 0x0F#8 n) mp rex 0xBA#8 modrm sib).run σ =
      (x86_bt_bts_btr_btc_0f_ba pm sr tr (pf66 0x0F#8 n) rex 0xBA#8 modrm sib).run σ := by
  rw [dispatch_BA5 (pf66_lck _ _) hreg]

theorem dispatch16_btc_ba {pm sr tr n mp rex modrm sib} (hreg : _get_modr_m_reg modrm = 7#3)
    (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pf66 0x0F#8 n) mp rex 0xBA#8 modrm sib).run σ =
      (x86_bt_bts_btr_btc_0f_ba pm sr tr (pf66 0x0F#8 n) rex 0xBA#8 modrm sib).run σ := by
  rw [dispatch_BA7 (pf66_lck _ _) hreg]

end Decode

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (b r : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem btsRR16_instrEffect :
    (instrEffect k (.regular aw .W16 (.bts (.low b .W16) (.reg (.low r .W16)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 16).toNat % 16),
          zf := dat.status.zf },
        regs := dat.regs.set64 b ((dat.regs.get64 b).replaceLow ((dat.regs.get64 b).setWidth 16 |||
          1#16 <<< (((dat.regs.get64 r).setWidth 16).toNat % 16))) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : (dat.regs.get (.low b .W16)).getLsbD ((dat.regs.get (.low r .W16)).toNat % 16) =
      (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 16).toNat % 16) := by
    rw [Rot816.get_low16, Rot816.get_low16, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf, ← Rot816.get_low16, ← Rot816.get_low16]
  exact Iff.rfl

theorem btsRI16_instrEffect :
    (instrEffect k (.regular aw .W16 (.bts (.low b .W16) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (immBit k e 16),
          zf := dat.status.zf },
        regs := dat.regs.set64 b ((dat.regs.get64 b).replaceLow ((dat.regs.get64 b).setWidth 16 |||
          1#16 <<< (immBit k e 16))) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : ∀ n, (dat.regs.get (.low b .W16)).getLsbD (n % 16) =
      (dat.regs.get64 b).getLsbD (n % 16) := fun n => by
    rw [Rot816.get_low16, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf, ← Rot816.get_low16]
  exact Iff.rfl

theorem btcRR16_instrEffect :
    (instrEffect k (.regular aw .W16 (.btc (.reg (.low b .W16))
      (.regOrMem (.reg (.low r .W16))))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 16).toNat % 16),
          zf := dat.status.zf },
        regs := dat.regs.set64 b ((dat.regs.get64 b).replaceLow ((dat.regs.get64 b).setWidth 16 ^^^
          1#16 <<< (((dat.regs.get64 r).setWidth 16).toNat % 16))) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : (dat.regs.get (.low b .W16)).getLsbD ((dat.regs.get (.low r .W16)).toNat % 16) =
      (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 16).toNat % 16) := by
    rw [Rot816.get_low16, Rot816.get_low16, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf, ← Rot816.get_low16, ← Rot816.get_low16]
  exact Iff.rfl

theorem btcRI16_instrEffect :
    (instrEffect k (.regular aw .W16 (.btc (.reg (.low b .W16)) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with
        status := { st with
          cf := (dat.regs.get64 b).getLsbD (immBit k e 16),
          zf := dat.status.zf },
        regs := dat.regs.set64 b ((dat.regs.get64 b).replaceLow ((dat.regs.get64 b).setWidth 16 ^^^
          1#16 <<< (immBit k e 16))) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : ∀ n, (dat.regs.get (.low b .W16)).getLsbD (n % 16) =
      (dat.regs.get64 b).getLsbD (n % 16) := fun n => by
    rw [Rot816.get_low16, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [immBit_trunc k e 16 16 (by decide) (by decide)]
  rw [← hcf, ← Rot816.get_low16]
  exact Iff.rfl

end Kraken

/-! ## The four forms -/

/-- `bts r16, r16`. -/
def BtsRR16 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W16 (.bts (.low b .W16) (.reg (.low r .W16)))

/-- `bts r16, imm8`. -/
def BtsRI16 (i : Instr) : Prop := ∃ aw b e, i = .regular aw .W16 (.bts (.low b .W16) (.imm e))

/-- `btc r16, r16`. -/
def BtcRR16 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W16 (.btc (.reg (.low b .W16)) (.regOrMem (.reg (.low r .W16))))

/-- `btc r16, imm8`. -/
def BtcRI16 (i : Instr) : Prop :=
  ∃ aw b e, i = .regular aw .W16 (.btc (.reg (.low b .W16)) (.imm e))

set_option hygiene false in
/-- The 16-bit register-offset proof: `opc` the second opcode byte, `eff` the Kraken effect
lemma, `ex` the model's exec lemma, `dsp` the dispatch lemma. -/
local macro "bts16_rr_sim" opc:term:max eff:ident ex:ident dsp:ident : tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, b, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := [0x66]) (W := false) (opc := [0x0f, $opc])
    (rc := Enc.regCode (.low r .W16)) (r := Reg.low b .W16)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.btcOp, Enc.btOp, Enc.opsz]; rfl) hbs
  change bs = [0x66] ++ rx ++ [0x0f, $opc] ++ [Enc.modrm 3 (Enc.regNum r) (Enc.regNum b)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regNum r) (Enc.regNum b) (by decide)
  have hl' : bs.length = rx.length + 4 := by
    rw [hbs']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  obtain ⟨pn, hfde⟩ := decode_66_two (op := $opc) (mb := Enc.modrm 3 (Enc.regNum r) (Enc.regNum b)) hm hrip hrx
    ⟨[], by rw [hbs']; simp⟩ hbytes
    (fun j hj => hcan j (by omega)) hmd3 (fun pn => by revert pn; decide) (by decide)
  have hbi := regIdx_bit (k := 0#2) b hB
  have hri := regIdx_bit (k := 2#2) r hRb
  obtain ⟨p, a, sg, o, cs, hexec⟩ := $ex:ident (sib := 0#8) hm (rx.length + 4) (by omega)
    (fun j hj => hcan j (by omega)) (pf66_adr _ _) (pf66_seg _ _) (pf66_opr _ _) hW hmd3 hf
    (by rw [hrm, hbi.1]; exact hR.regs.1 b) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun := hfde.trans (($dsp σ).trans hexec)
  simp only [btsPost, btFlags_eq, hrm, hbi.1, Sim.Rot816.mergeLow16_eq] at hrun
  rw [hfz, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o, ← hl'] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR b hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1))

set_option hygiene false in
/-- The 16-bit imm8-offset proof (`66 0F BA /d ib`); arguments as `bts16_rr_sim`. -/
local macro "bts16_ri_sim" d:term:max eff:ident ex:ident dsp:ident : tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr_imm8 (pre := [0x66]) (W := false) (opc := [0x0f, 0xba])
    (rc := Enc.digit $d) (r := Reg.low b .W16) (e := e)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.btcOp, Enc.btOp, Enc.opsz]; rfl) hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hbs'
  change bs = [0x66] ++ rx ++ [0x0f, 0xba] ++ [Enc.modrm 3 $d (Enc.regNum b)] ++ Enc.leBytes v 1
    at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, -, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 $d (Enc.regNum b) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 := ⟨_, rfl⟩
  have hl' : bs.length = M + 1 := by rw [hbs']; simp [Enc.leBytes]; omega
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 M)]? =
      some (BitVec.ofInt 8 v) := by
    have := hbytes M (by omega)
    rw [this, ← leBytes_one]
    congr 2
    simp [hbs', hM, Enc.leBytes]
  obtain ⟨pn, hfde⟩ := decode_66_two (op := 0xba) (mb := Enc.modrm 3 $d (Enc.regNum b)) hm hrip hrx
    ⟨Enc.leBytes v 1, by rw [hbs']; simp⟩ hbytes
    (fun j hj => hcan j (by omega)) hmd3 (fun pn => by revert pn; decide) (by decide)
  rw [← hM] at hfde
  have hbi := regIdx_bit (k := 0#2) b hB
  have hregd : _get_modr_m_reg (Enc.modrm 3 $d (Enc.regNum b)).toBitVec = BitVec.ofNat 3 $d := hreg
  obtain ⟨p, a, sg, o, cs, hexec⟩ := $ex:ident (sib := 0#8) hm hrip M (by omega)
    (fun j hj => hcan j (by omega)) (pf66_adr _ _) (pf66_seg _ _) (pf66_opr _ _) hW hmd3 hregd
    hib hf (by rw [hrm, hbi.1]; exact hR.regs.1 b)
  have hrun := hfde.trans (($dsp hregd σ).trans hexec)
  have hbit : (BitVec.ofInt 8 v).toNat % 16 = immBit k e 16 := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt, hlen]
    rfl
  simp only [btsPost, btFlags_eq, hbit, hrm, hbi.1, Sim.Rot816.mergeLow16_eq] at hrun
  rw [hfz, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o, ← hl'] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_gpr_flags_rip hR b hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1))

theorem instrSim_btsRR16 : InstrSimFor Enc.enc BtsRR16 := by
  bts16_rr_sim 0xab btsRR16_instrEffect bts16_ab_exec_run dispatch16_bts_ab

theorem instrSim_btcRR16 : InstrSimFor Enc.enc BtcRR16 := by
  bts16_rr_sim 0xbb btcRR16_instrEffect btc16_bb_exec_run dispatch16_btc_bb

theorem instrSim_btsRI16 : InstrSimFor Enc.enc BtsRI16 := by
  bts16_ri_sim 5 btsRI16_instrEffect bts16_ba_exec_run dispatch16_bts_ba

theorem instrSim_btcRI16 : InstrSimFor Enc.enc BtcRI16 := by
  bts16_ri_sim 7 btcRI16_instrEffect btc16_ba_exec_run dispatch16_btc_ba

end KrakenRefinement.Sim.Bts
