import KrakenRefinement.Sim.Forms.ExtMisc.Jmp
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage S7: `jmp m64` and `call m64` with any address-size-64 operand

`JmpMemAny`, `CallMemAny`: the proofs of `JmpMem`, `CallMem` (`Sim/Forms/ExtMisc/Jmp.lean`) with the generic
operand lemmas `enc_gshape` and `operand_any` (`Sim/Lib/AddrAny.lean`) in place of
`enc_ashape_ix` and `operand_ix`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Control
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Control
open KrakenRefinement.Sim.ExtMisc KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny

/-- `jmp [m]`, any operand at address size 64. -/
def JmpMemAny (i : Instr) : Prop :=
  ∃ mA, i = .regular .W64 .W64 (.jmp (.mem mA))

/-- `call [m]`, any operand at address size 64. -/
def CallMemAny (i : Instr) : Prop :=
  ∃ mA, i = .regular .W64 .W64 (.call (.mem mA))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem jmpMemAny_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W64 (.jmp (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun t d => .done ⟨d, Int64.ofBitVec t⟩)).All P :=
  Iff.rfl

theorem callMemAny_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W64 (.call (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun t d => ({ d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp - Width.W64.bytesv) }.store
        (d.regs.get64 .rsp - Width.W64.bytesv) (w := .W64)
        (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)).toBitVec
        (fun d' => Effects.done ⟨d', Int64.ofBitVec t⟩)))).All P :=
  Iff.rfl

end Kraken

theorem instrSim_jmpMemAny : InstrSimFor Enc.enc JmpMemAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0xff]) (rc := Enc.digit 4) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.branchOp]) hbs
  change GShape _ _ ([] ++ rx ++ [0xff]) 4 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [jmpMemAny_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [← hlen] at hl8
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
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
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  have htc : Canonical (BitVec.ofInt 64 (Int.ofBytes bs8)) := by simpa using hC.1
  have hrun := jmp_ff_exec_run hm M n (by omega) (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (hreg.trans rfl)
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size8_run hm hrip hcw (fun j => (bs8[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [hv]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]) htc
  exact sim_jmp_rip hR (hfde.trans hrun) hQ rfl (by simp) hC.1

theorem instrSim_callMemAny : InstrSimFor Enc.enc CallMemAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0xff]) (rc := Enc.digit 2) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.branchOp]) hbs
  change GShape _ _ ([] ++ rx ++ [0xff]) 2 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [callMemAny_instrEffect] at hstep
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
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  have htc : Canonical (BitVec.ofInt 64 (Int.ofBytes bs8)) := by simpa using hC.1
  have hwin : ∀ j < 8, s.data.regs.get64 .rsp - Width.W64.bytesv + BitVec.ofNat 64 j ∈
      s.data.dmem := mem_of_loadBytes hlw
  obtain ⟨hcs, -⟩ := MemAgree.load hR.dmem hlw
  have hs : ∀ j ≤ 7, Canonical (s.data.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [← bytesv_W64]; exact hcs j (by omega)
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := call_ff_exec_run_pf hm hrip M n (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) (hreg.trans rfl)
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M 0#3 (by simp; omega) rfl)
      (rme_size8_run hm hrip hcw (fun j => (bs8[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [hv]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]) htc (hR.regs.1 .rsp) hs
  rw [hnext, ← bytesv_W64] at hrun
  exact sim_call_post hR he hwin (hfde.trans hrun) hQ (by simp) hC.1

end KrakenRefinement.Sim.AddrAny
