import KrakenRefinement.Sim.Forms.ExtMisc.Movsx
import KrakenRefinement.Sim.Forms.NarrowRI.Enc
import KrakenRefinement.Model.Forms.Bt.Exec
import KrakenRefinement.Sim.Forms.AluImm.ShiftKraken

/-!
# Stage E11 (`Bt`): `bt r64|r32, r|imm8` (EXTEND-ABC §1.1, A-8)

`BtRR64`, `BtRR32`: `bt` with a register base and a register offset of the same width
(`[REX] 0F A3 /r`, the offset in ModRM `reg`); `BtRI64`, `BtRI32`: an imm8 offset
(`[REX] 0F BA /4 ib`). Every base and offset register, every imm8 the encoder admits
(`inSU 8`), every address-size tag. Kraken (`Sem:913-918`) sets CF to bit `offset mod width` of
the base, keeps ZF, and leaves PF AF SF OF undefined (`undefined` over all status values, ∀).
The model (`Model/Forms/Bt/Exec.lean`) writes CF the same and draws PF AF SF OF; the simulated
Kraken outcome takes the model's four bits. Kraken's effect is unfolded by `Iff.rfl`
(`btRR64_instrEffect` …); the encoder's bytes by `enc_rr` (register offset) and `enc_rr_imm8`;
the decode by `decode_two`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Bt
open KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Bt

section Kraken
variable [Host] (k : Nat) (aw : Width) (b r : Reg64) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem btRR64_instrEffect :
    (instrEffect k (.regular aw .W64 (.bt (.low b .W64) (.reg (.low r .W64)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with status := { st with
        cf := (dat.regs.get64 b).getLsbD ((dat.regs.get64 r).toNat % 64), zf := dat.status.zf } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem btRR32_instrEffect :
    (instrEffect k (.regular aw .W32 (.bt (.low b .W32) (.reg (.low r .W32)))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with status := { st with
        cf := (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 32).toNat % 32),
        zf := dat.status.zf } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : (dat.regs.get (.low b .W32)).getLsbD ((dat.regs.get (.low r .W32)).toNat % 32) =
      (dat.regs.get64 b).getLsbD (((dat.regs.get64 r).setWidth 32).toNat % 32) := by
    rw [get_low32, get_low32, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf]
  exact Iff.rfl

/-- The bit offset Kraken reads from an imm8 at width `w` (`Sem:566`). -/
abbrev immBit (e : ConstExpr) (n : Nat) : Nat :=
  ((e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.setWidth
    8).toNat % n

theorem btRI64_instrEffect :
    (instrEffect k (.regular aw .W64 (.bt (.low b .W64) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with status := { st with
        cf := (dat.regs.get64 b).getLsbD (immBit k e 64), zf := dat.status.zf } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64]
  exact Iff.rfl

theorem btRI32_instrEffect :
    (instrEffect k (.regular aw .W32 (.bt (.low b .W32) (.imm e))) dat).All P ↔
    ∀ st : StatusFlags, P ⟨{ dat with status := { st with
        cf := (dat.regs.get64 b).getLsbD (immBit k e 32), zf := dat.status.zf } },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have hcf : (dat.regs.get (.low b .W32)).getLsbD (immBit k e 32) =
      (dat.regs.get64 b).getLsbD (immBit k e 32) := by
    rw [get_low32, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt]
  rw [← hcf]
  exact Iff.rfl

end Kraken

/-! ## The encoder's bytes -/

/-- `enc_rr` with an imm8 after the ModRM byte (`0F BA /4 ib`). -/
theorem enc_rr_imm8 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {w : Width} {r : Reg w}
    {e : ConstExpr}
    (hop : Enc.encodeAt L a h i = Enc.withModRM pre W rc (Enc.regMod r) opc [[Enc.imm8 e]] >>=
      Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    ∃ rx, Enc.rex W (decide (8 ≤ rc.num)) false (decide (8 ≤ (Enc.regCode r).num))
        (rc.needRex || (Enc.regCode r).needRex) (rc.noRex || (Enc.regCode r).noRex) = some rx ∧
      bs = pre ++ rx ++ opc ++ [Enc.modrm 3 rc.num (Enc.regCode r).num] ++
        Enc.leBytes (Narrow.immV L a bs e) 1 := by
  simp only [Enc.encode, hop, Enc.withModRM, Enc.regMod] at he
  cases hr : Enc.rex W (decide (8 ≤ rc.num)) false (decide (8 ≤ (Enc.regCode r).num))
      (rc.needRex || (Enc.regCode r).needRex) (rc.noRex || (Enc.regCode r).noRex) with
  | none => simp [hr] at he
  | some rx =>
    simp only [hr, Option.bind_eq_bind, Option.bind_some, List.nil_append] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · cases he
        obtain ⟨c, hc, hres⟩ := firstFit_mem hbs'
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.mem_singleton] at hc
        subst hc
        rw [show Enc.lits (pre ++ rx ++ opc) ++ [Enc.Piece.lit (Enc.modrm 3 rc.num
          (Enc.regCode r).num)] ++ [Enc.imm8 e] = Enc.lits (pre ++ rx ++ opc ++ [Enc.modrm 3 rc.num
          (Enc.regCode r).num]) ++ [Enc.imm8 e] by simp [Enc.lits]] at hres
        exact ⟨rx, rfl, (Narrow.resolve_imm hres).1⟩
      · simp at he
    · simp at he

/-! ## The four forms -/

/-- `bt r64, r64`. -/
def BtRR64 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W64 (.bt (.low b .W64) (.reg (.low r .W64)))

/-- `bt r32, r32`. -/
def BtRR32 (i : Instr) : Prop :=
  ∃ aw b r, i = .regular aw .W32 (.bt (.low b .W32) (.reg (.low r .W32)))

/-- `bt r64, imm8`. -/
def BtRI64 (i : Instr) : Prop := ∃ aw b e, i = .regular aw .W64 (.bt (.low b .W64) (.imm e))

/-- `bt r32, imm8`. -/
def BtRI32 (i : Instr) : Prop := ∃ aw b e, i = .regular aw .W32 (.bt (.low b .W32) (.imm e))

section Dispatch
variable [SailChoice]

theorem dispatch_bt_a3 {pm sr tr pn mp rex modrm sib} (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex 0xA3#8 modrm sib).run σ =
      (x86_bt_0f_a3 pm sr tr (pfOf 0x0F#8 pn) rex 0xA3#8 modrm sib).run σ := by
  rw [dispatch_A3, pfOf_lck]; simp

theorem dispatch_bt_ba {pm sr tr pn mp rex modrm sib} (hreg : _get_modr_m_reg modrm = 4#3)
    (σ : XState) :
    (two_byte_opcode_execute pm sr tr (pfOf 0x0F#8 pn) mp rex 0xBA#8 modrm sib).run σ =
      (x86_bt_bts_btr_btc_0f_ba pm sr tr (pfOf 0x0F#8 pn) rex 0xBA#8 modrm sib).run σ := by
  rw [dispatch_BA4 (pfOf_lck _ _) hreg]

end Dispatch

set_option hygiene false in
/-- The register-offset proof (`0F A3 /r`) at one width: `W` is REX.W, `w` the width, `eff` the
Kraken effect lemma, `ex` the model's exec lemma. -/
local macro "bt_rr_sim" W:term:max w:term:max eff:ident ex:ident : tactic => `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, b, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := []) (W := $W) (opc := [0x0f, 0xa3])
    (rc := Enc.regCode (.low r $w)) (r := Reg.low b $w)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.btOp, Enc.opsz]; rfl) hbs
  change bs = [] ++ rx ++ [0x0f, 0xa3] ++ [Enc.modrm 3 (Enc.regNum r) (Enc.regNum b)] at hbs'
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
      ([] ++ rx ++ [(0x0f : UInt8), 0xa3]).length)]? =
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
  have hrun := hfde.trans ((dispatch_bt_a3 σ).trans hexec)
  simp only [btPost, btFlags_eq] at hrun
  rw [hfz, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o, ← hl'] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_flags_rip hR hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc])
    hC.1))

set_option hygiene false in
/-- The imm8-offset proof (`0F BA /4 ib`) at one width `n` (64 or 32); arguments as `bt_rr_sim`. -/
local macro "bt_ri_sim" W:term:max w:term:max n:term:max eff:ident ex:ident : tactic =>
    `(tactic| (
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr_imm8 (pre := []) (W := $W) (opc := [0x0f, 0xba])
    (rc := Enc.digit 4) (r := Reg.low b $w) (e := e)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.btOp, Enc.opsz]; rfl) hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hbs'
  change bs = [] ++ rx ++ [0x0f, 0xba] ++ [Enc.modrm 3 4 (Enc.regNum b)] ++ Enc.leBytes v 1
    at hbs'
  have hrxl := rx_len hrex
  obtain ⟨hW, -, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [$eff:ident, ← hlen] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨-, -, -, hfz, -, -⟩ := flagsAgree_bits hR.flags hf
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 4 (Enc.regNum b) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 := ⟨_, rfl⟩
  have hl' : bs.length = M + 1 := by rw [hbs']; simp [Enc.leBytes]; omega
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0x0f : UInt8), 0xba]).length)]? =
      some (Enc.modrm 3 4 (Enc.regNum b)).toBitVec := by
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
    ⟨[Enc.modrm 3 4 (Enc.regNum b)] ++ Enc.leBytes v 1, by rw [hbs']; simp⟩ hbytes 0
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj ⊢; omega)) (fun pn => by revert pn; decide)
    (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M (by simp; omega)
  have hbi := regIdx_bit (k := 0#2) b hB
  have hreg4 : _get_modr_m_reg (Enc.modrm 3 4 (Enc.regNum b)).toBitVec = 4#3 := hreg
  obtain ⟨p, a, sg, o, cs, hexec⟩ := $ex:ident (sib := 0#8) hm hrip M (by omega)
    (fun j hj => hcan j (by omega)) pn hW hmd3 hreg4 hib hf
    (by rw [hrm, hbi.1]; exact hR.regs.1 b)
  have hrun := hfde.trans ((dispatch_bt_ba hreg4 σ).trans hexec)
  have hbit : (BitVec.ofInt 8 v).toNat % $n = immBit k e $n := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt, hlen]
    rfl
  simp only [btPost, btFlags_eq, hbit] at hrun
  rw [hfz, ← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
    ← bool_to_bits_getLsbD sg, ← bool_to_bits_getLsbD o, ← hl'] at hrun
  obtain ⟨hQ, hC⟩ := hstep ⟨false, p.getLsbD 0, a.getLsbD 0, false, sg.getLsbD 0, o.getLsbD 0⟩
  exact sim_flags_rip hR hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc])
    hC.1))

theorem instrSim_btRR64 : InstrSimFor Enc.enc BtRR64 := by
  bt_rr_sim true .W64 btRR64_instrEffect bt_a3_exec_run

theorem instrSim_btRR32 : InstrSimFor Enc.enc BtRR32 := by
  bt_rr_sim false .W32 btRR32_instrEffect bt32_a3_exec_run

theorem instrSim_btRI64 : InstrSimFor Enc.enc BtRI64 := by
  bt_ri_sim true .W64 64 btRI64_instrEffect bt_ba_exec_run

theorem instrSim_btRI32 : InstrSimFor Enc.enc BtRI32 := by
  bt_ri_sim false .W32 32 btRI32_instrEffect bt32_ba_exec_run

end KrakenRefinement.Sim.Bt
