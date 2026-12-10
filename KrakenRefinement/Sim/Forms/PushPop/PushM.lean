import KrakenRefinement.Sim.Forms.AddrAny.Jmp
import KrakenRefinement.Sim.Forms.PushPop.Post
import KrakenRefinement.Sim.Forms.NarrowMov.Push16
import KrakenRefinement.Model.Forms.PushPop.PushM

/-!
# Round 4 stage P1: `push qword [m]` and `push word [m]`, any address-size-64 operand

`PushM64Any`, `PushM16Any`: `push` of a memory operand at W64 (`[REX] FF /6`) and W16
(`66 [REX] FF /6`), every operand `Enc.enc` encodes at address size 64 (S7's `enc_gshape`,
`operand_any`). Kraken (`Sem:613`) reads the operand at the address computed from the old
registers, then sets `rsp := rsp - 8` (or `- 2`) and stores the value there, so
`push [rsp + d]` reads at the old `rsp` (SDM PUSH). The model (`pushm64_exec_run`,
`pushm16_exec_run`) reads the operand before `write_sptr` in the same way. Both the operand and
the new stack slot must lie in Kraken's data memory.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.PushPop
open KrakenRefinement.Model.NarrowMov KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny
open KrakenRefinement.Sim.NarrowMov (bytesv_W16)

namespace KrakenRefinement.Sim.PushPop

/-- `push qword [m]`, any operand at address size 64. -/
def PushM64Any (i : Instr) : Prop :=
  ∃ mA, i = .regular .W64 .W64 (.push (.regOrMem (.mem mA)))

/-- `push word [m]`, any operand at address size 64. -/
def PushM16Any (i : Instr) : Prop :=
  ∃ mA, i = .regular .W64 .W16 (.push (.regOrMem (.mem mA)))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem pushM64Any_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W64 (.push (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d => ({ d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp - Width.W64.bytesv) }.store
        (d.regs.get64 .rsp - Width.W64.bytesv) (w := .W64) v
        (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem pushM16Any_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W16 (.push (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d => ({ d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp - Width.W16.bytesv) }.store
        (d.regs.get64 .rsp - Width.W16.bytesv) (w := .W16) v
        (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

end Kraken

theorem instrSim_pushM64Any : InstrSimFor Enc.enc PushM64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0xff]) (rc := Enc.digit 6) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.pushOp]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0xff]) 6 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [pushM64Any_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store64_all hstep
  rw [← hlen] at hl8
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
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
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hlw
  obtain ⟨hcs, -⟩ := MemAgree.load hR.dmem hlw
  have hs : ∀ j ≤ 7, Canonical (s.data.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W64]; exact hcs j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := pushm64_exec_run (val := BitVec.ofInt 64 (Int.ofBytes bs8)) hm hrip M n (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) (hreg.trans rfl)
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size8_run hm hrip hcw (fun j => (bs8[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [rbAcc8_ofBytes]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend])
    (hR.regs.1 .rsp) hs
  rw [hnext, ← bytesv_W64] at hrun
  exact sim_rsp_storeN_rip (n := 8) (by decide) hR he hwin (hfde.trans hrun) hQ rfl rfl rfl rfl
    rfl (by simp [← hpc]) hC.1

theorem instrSim_pushM16Any : InstrSimFor Enc.enc PushM16Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := [0x66]) (W := false)
    (opc := [0xff]) (rc := Enc.digit 6) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.pushOp]; rfl) hbs
  change GShape _ _ ([0x66] ++ rx ++ [0xff]) 6 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [pushM16Any_instrEffect] at hstep
  obtain ⟨bs2, hl2, hstep⟩ := load16_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store16_all hstep
  rw [← hlen] at hl2
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl2
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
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
  have hrun := pushm16_exec_run (val := BitVec.ofInt 16 (Int.ofBytes bs2)) hm hrip M n (by omega)
    (by omega) (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) hW
    (hreg.trans rfl)
    (fun seg hs => operand_mem_run hm 2 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega)) (fun j => (bs2[j]?.getD 0).toBitVec)
        hmb seg hs _ _))
    (by rw [rbAccN_ofBytes]; apply BitVec.eq_of_toNat_eq
        simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend])
    (hR.regs.1 .rsp) hs
  rw [hnext, ← bytesv_W16] at hrun
  exact sim_rsp_storeN_rip (n := 2) (by decide) hR he hwin (hfde.trans hrun) hQ rfl rfl rfl rfl
    rfl (by simp [← hpc]) hC.1

end KrakenRefinement.Sim.PushPop
