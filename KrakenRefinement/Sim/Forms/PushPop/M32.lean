import KrakenRefinement.Sim.Forms.PushPop.PopM
import KrakenRefinement.Sim.Lib.AddrAny32
import KrakenRefinement.Model.Forms.PushPop.M67
import KrakenRefinement.Model.Forms.Addr32.Movzx

/-!
# Round 4 stage P1: `push [m]` and `pop [m]` at W64 and W16, address size 32

`PushM64A32`, `PushM16A32`, `PopM64A32`, `PopM16A32`: the memory forms of
`Sim/Forms/PushPop/PushM.lean` and `PopM.lean` at address size 32 (`67 [66] [REX] FF /6` and
`67 [66] [REX] 8F /0`), every operand the encoder emits there: a base register (with or without an
index) or no base (absolute `[disp32]`, index-only). A `rip` base is in no predicate (the base is
`Option Reg64`; eip-relative has no encoding). Only the operand's address is computed at 32 bits
(Kraken's `krAddrAny32`, the model's effective address at `p4 = true`); the stack pointer moves by
8 or 2 at 64 bits on both sides (Kraken `Sem:613`/`Sem:617` use `get64 .rsp`; the model's
`read_sptr`/`write_sptr` ignore the address size in 64-bit mode). As at address size 64,
`push [m]` reads the operand before `rsp` moves, and `pop [m]` computes the destination address
from the registers after `rsp` moves (`operand_any32` in both register states, `ea32_same`).
The proofs are those of the address-size-64 forms with S7 pass 4's swaps: `enc_gshape32`,
`operand_any32`, `decode_one32`, and the model handlers at `adr = 67` (`Model/Forms/PushPop/M67.lean`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.PushPop
open KrakenRefinement.Model.NarrowMov KrakenRefinement.Model.Addr32 KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.Addr32
open KrakenRefinement.Sim.NarrowMov (bytesv_W16)

namespace KrakenRefinement.Sim.PushPop

/-- `push qword [m]` at address size 32, a base register or none. -/
def PushM64A32 (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W64 (.push (.regOrMem (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

/-- `push word [m]` at address size 32, a base register or none. -/
def PushM16A32 (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W16 (.push (.regOrMem (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

/-- `pop qword [m]` at address size 32, a base register or none. -/
def PopM64A32 (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W64 (.pop (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `pop word [m]` at address size 32, a base register or none. -/
def PopM16A32 (i : Instr) : Prop :=
  ∃ bo ix e, i = .regular .W32 .W16 (.pop (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem pushM64A32_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W64 (.push (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d => ({ d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp - Width.W64.bytesv) }.store
        (d.regs.get64 .rsp - Width.W64.bytesv) (w := .W64) v
        (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem pushM16A32_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W16 (.push (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d => ({ d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp - Width.W16.bytesv) }.store
        (d.regs.get64 .rsp - Width.W16.bytesv) (w := .W16) v
        (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem popM64A32_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W64 (.pop (.mem mA))) dat).All P ↔
    (dat.load (dat.regs.get64 .rsp) .W64
      (fun v d => ({ d with regs := d.regs.set64 .rsp (dat.regs.get64 .rsp + Width.W64.bytesv) }.store
        (krAddrAny32 (d.regs.set64 .rsp (dat.regs.get64 .rsp + Width.W64.bytesv)) mA
          ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) (w := .W64) v
        (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem popM16A32_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W16 (.pop (.mem mA))) dat).All P ↔
    (dat.load (dat.regs.get64 .rsp) .W16
      (fun v d => ({ d with regs := d.regs.set64 .rsp (dat.regs.get64 .rsp + Width.W16.bytesv) }.store
        (krAddrAny32 (d.regs.set64 .rsp (dat.regs.get64 .rsp + Width.W16.bytesv)) mA
          ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) (w := .W16) v
        (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

end Kraken

section Lemmas
variable [SailChoice]

/-- An address-size-32 effective-address run decoded in a second register state with the same
memory, restated at the ModRM and SIB bytes of the first decode (`opAtG_same` at `p4 = true`). -/
theorem ea32_same {σ σ' : XState} {pc : BitVec 64} {P : List UInt8} {rg rmv : Nat}
    {rx : BitVec 8} {ea' : BitVec 64} {n' : Nat} (hmem : σ'.mem = σ.mem) {md s md' s' : Nat}
    {sb sb' : BitVec 8}
    (hmb : σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg rmv).toBitVec)
    (hsib : (s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb))
    (hmb' : σ'.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md' rg rmv).toBitVec)
    (hsib' : (s' = 0 ∧ x86_decode_sib_p (Enc.modrm md' rg rmv).toBitVec false = false ∧ sb' = 0#8) ∨
      (s' = 1 ∧ x86_decode_sib_p (Enc.modrm md' rg rmv).toBitVec false = true ∧
        σ'.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb'))
    (hea' : ∀ M, M = P.length + 1 + s' →
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        rx (_get_modr_m_r_m (Enc.modrm md' rg rmv).toBitVec)
        (_get_modr_m_mod (Enc.modrm md' rg rmv).toBitVec) sb' 0#3).run σ' =
          .ok (ea', (n' : Int)) σ') :
    ∀ M, M = P.length + 1 + s →
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        rx (_get_modr_m_r_m (Enc.modrm md rg rmv).toBitVec)
        (_get_modr_m_mod (Enc.modrm md rg rmv).toBitVec) sb 0#3).run σ' =
          .ok (ea', (n' : Int)) σ' := by
  rw [hmem] at hmb' hsib'
  have hm : (Enc.modrm md rg rmv).toBitVec = (Enc.modrm md' rg rmv).toBitVec := by
    rw [hmb] at hmb'; exact Option.some.inj hmb'
  intro M hM
  have hss : s' = s ∧ sb' = sb := by
    rcases hsib with ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, h2⟩ <;>
    rcases hsib' with ⟨rfl, h1', rfl⟩ | ⟨rfl, h1', h2'⟩
    · exact ⟨rfl, rfl⟩
    · rw [← hm, h1] at h1'; cases h1'
    · rw [← hm, h1] at h1'; cases h1'
    · rw [h2] at h2'; exact ⟨rfl, (Option.some.inj h2').symm⟩
  obtain ⟨rfl, rfl⟩ := hss
  rw [hm]
  exact hea' M hM

end Lemmas

theorem instrSim_pushM64A32 : InstrSimFor Enc.enc PushM64A32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (A := mA) (pre := []) (W := false)
    (opc := [0xff]) (rc := Enc.digit 6) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.pushOp]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xff]) 6 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [pushM64A32_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store64_all hstep
  rw [← hlen] at hl8
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hlw
  obtain ⟨hcs, -⟩ := MemAgree.load hR.dmem hlw
  have hs : ∀ j ≤ 7, Canonical (s.data.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W64]; exact hcs j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := pushm64_67_exec_run (val := BitVec.ofInt 64 (Int.ofBytes bs8)) hm hrip M n
    (by omega) (by omega) (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr)
    (hreg.trans rfl)
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip hcw (fun j => (bs8[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [rbAcc8_ofBytes]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend])
    (hR.regs.1 .rsp) hs
  rw [hnext, ← bytesv_W64] at hrun
  exact sim_rsp_storeN_rip (n := 8) (by decide) hR he hwin (hfde.trans hrun) hQ rfl rfl rfl rfl
    rfl (by simp [← hpc]) hC.1

theorem instrSim_pushM16A32 : InstrSimFor Enc.enc PushM16A32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (A := mA) (pre := [0x66])
    (W := false) (opc := [0xff]) (rc := Enc.digit 6) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.pushOp]; rfl) hbs
  change GShape _ _ ([0x67] ++ [0x66] ++ rx ++ [0xff]) 6 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [pushM16A32_instrEffect] at hstep
  obtain ⟨bs2, hl2, hstep⟩ := load16_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store16_all hstep
  rw [← hlen] at hl2
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl2
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := [0x66])
    (Or.inr rfl) hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hwin := mem_of_loadBytesN hlw
  obtain ⟨hcs, -⟩ := MemAgree.loadN hR.dmem hlw
  have hs : ∀ j ≤ 1, Canonical (s.data.regs.get64 .rsp - 2#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W16]; exact hcs j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := pushm16_67_exec_run (val := BitVec.ofInt 16 (Int.ofBytes bs2)) hm hrip M n
    (by omega) (by omega) (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) hW
    (hreg.trans rfl)
    (fun seg hs => operand_mem67_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega)) (fun j => (bs2[j]?.getD 0).toBitVec)
        hmb seg hs _ _))
    (by rw [rbAccN_ofBytes]; apply BitVec.eq_of_toNat_eq
        simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend])
    (hR.regs.1 .rsp) hs
  rw [hnext, ← bytesv_W16] at hrun
  exact sim_rsp_storeN_rip (n := 2) (by decide) hR he hwin (hfde.trans hrun) hQ rfl rfl rfl rfl
    rfl (by simp [← hpc]) hC.1

theorem instrSim_popM64A32 : InstrSimFor Enc.enc PopM64A32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (A := mA) (pre := []) (W := false)
    (opc := [0x8f]) (rc := Enc.digit 0) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.popOp]; rfl) hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x8f]) 0 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [popM64A32_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store64_all hstep
  rw [← hlen] at hlw hQ hC
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  have hsp8 : Canonical (s.data.regs.get64 .rsp + 8#64) := by
    have := hC.2
    rw [rspOf, get64_set64_self] at this
    exact this
  have hs : ∀ j ≤ 8, Canonical (s.data.regs.get64 .rsp + BitVec.ofNat 64 j) := fun j hj => by
    rcases Nat.lt_or_ge j 8 with hj' | hj'
    · exact hcw j (by omega)
    · rw [show j = 8 by omega]; exact hsp8
  -- the operand in the old and in the new register state
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  have hm1 := userMode64_gprSet hm hrip .rsp (s.data.regs.get64 .rsp + 8#64)
  have hrip1 : ({ σ with regs := gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 8#64) } :
      XState).regs.get? .rip = some s.pc.toBitVec := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hrip
  obtain ⟨md', sN', n', sb', -, -, hmbm', hsib', -, -, -, -, hea'⟩ :=
    operand_any32 hm1 hrip1 hsh hbytes hcan (rxv rx) hB hX hok hnrip
      (gprGet?_gprSet_agree hR.regs.1 .rsp (s.data.regs.get64 .rsp + 8#64))
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  have hea1 := ea32_same
    (σ' := { σ with regs := gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 8#64) }) rfl hmbm hsib hmbm' hsib' hea' M (by simp; omega)
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hwin : ∀ j < 8, _ + BitVec.ofNat 64 j ∈ s.data.dmem := mem_of_loadBytes hlw
  obtain ⟨hcd, -⟩ := MemAgree.load hR.dmem hlw
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := popm64_67_exec_run hm hrip M n (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) (hreg.trans rfl)
    hmod3 (hR.regs.1 .rsp) hs _ hmb (hea M (by simp; omega)) hea1 hcd
  rw [hnext, rbAcc8_ofBytes, gprSet_insert_rip] at hrun
  exact sim_rsp_storeN_rip (n := 8) (by decide) hR he hwin (hfde.trans hrun) hQ rfl
    (by rw [bytesv_W64]) rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_popM16A32 : InstrSimFor Enc.enc PopM16A32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 (A := mA) (pre := [0x66])
    (W := false) (opc := [0x8f]) (rc := Enc.digit 0) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.popOp]; rfl) hbs
  change GShape _ _ ([0x67] ++ [0x66] ++ rx ++ [0x8f]) 0 _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [popM16A32_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load16_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store16_all hstep
  rw [← hlen] at hlw hQ hC
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  have hsp8 : Canonical (s.data.regs.get64 .rsp + 2#64) := by
    have := hC.2
    rw [rspOf, get64_set64_self] at this
    exact this
  have hs : ∀ j ≤ 2, Canonical (s.data.regs.get64 .rsp + BitVec.ofNat 64 j) := fun j hj => by
    rcases Nat.lt_or_ge j 2 with hj' | hj'
    · exact hcw j (by omega)
    · rw [show j = 2 by omega]; exact hsp8
  -- the operand in the old and in the new register state
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  have hm1 := userMode64_gprSet hm hrip .rsp (s.data.regs.get64 .rsp + 2#64)
  have hrip1 : ({ σ with regs := gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 2#64) } :
      XState).regs.get? .rip = some s.pc.toBitVec := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hrip
  obtain ⟨md', sN', n', sb', -, -, hmbm', hsib', -, -, -, -, hea'⟩ :=
    operand_any32 hm1 hrip1 hsh hbytes hcan (rxv rx) hB hX hok hnrip
      (gprGet?_gprSet_agree hR.regs.1 .rsp (s.data.regs.get64 .rsp + 2#64))
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  have hea1 := ea32_same
    (σ' := { σ with regs := gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 2#64) }) rfl hmbm hsib hmbm' hsib' hea' M (by simp; omega)
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := [0x66])
    (Or.inr rfl) hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hwin := mem_of_loadBytesN hlw
  obtain ⟨hcd, -⟩ := MemAgree.loadN hR.dmem hlw
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := popm16_67_exec_run hm hrip M n (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) hW (hreg.trans rfl)
    hmod3 (hR.regs.1 .rsp) hs _ hmb (hea M (by simp; omega)) hea1
    (fun j hj => hcd j (by omega))
  rw [hnext, rbAccN_ofBytes, gprSet_insert_rip] at hrun
  exact sim_rsp_storeN_rip (n := 2) (by decide) hR he hwin (hfde.trans hrun) hQ rfl
    (by rw [bytesv_W16]) rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.PushPop
