import KrakenRefinement.Sim.Forms.NarrowMem.Movzx
import KrakenRefinement.Sim.Forms.Control.CallReg
import KrakenRefinement.Model.Forms.ExtMisc.Jmp

/-!
# E4 `ExtMisc`: indirect `jmp` and `call [mem]` (EXTEND-ABC §1.1, A-11)

* `JmpReg`: `jmp r64` (`FF /4`, mod = 11, REX.B for r8..r15), any address size;
* `JmpMem`: `jmp [b + e]` / `jmp [b + x*s + e]` (address and operand size 64);
* `CallMem`: `call [b + e]` / `call [b + x*s + e]` (address and operand size 64). The base is a
  GPR, so this is disjoint from `CallGot` (`[rip + e]`).

The model faults on a non-canonical target; Kraken does not check it, so the target's canonicity
comes from `CanonSucc` of Kraken's successor (`hC.1`), as for `CallReg` (I-1a). Memory forms
load the 8-byte target from Kraken's data memory (`Effects.All` is `False` otherwise).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Control
open KrakenRefinement.Model.ExtMisc KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Control

namespace KrakenRefinement.Sim.ExtMisc

/-- `jmp r64`. -/
def JmpReg (i : Instr) : Prop := ∃ aw r, i = .regular aw .W64 (.jmp (.reg (.low r .W64)))

/-- `jmp [b + e]` or `jmp [b + x*s + e]`. -/
def JmpMem (i : Instr) : Prop :=
  ∃ b ix e, i = .regular .W64 .W64 (.jmp (.mem ⟨some (.reg b), ix, e⟩))

/-- `call [b + e]` or `call [b + x*s + e]`. -/
def CallMem (i : Instr) : Prop :=
  ∃ b ix e, i = .regular .W64 .W64 (.call (.mem ⟨some (.reg b), ix, e⟩))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem jmpReg_instrEffect (aw : Width) (r : Reg64) :
    (instrEffect k (.regular aw .W64 (.jmp (.reg (.low r .W64)))) dat).All P ↔
    P ⟨dat, Int64.ofBitVec (dat.regs.get64 r)⟩ := by
  rw [← get_low64 dat.regs r]
  exact Iff.rfl

theorem jmpMem_instrEffect (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg b), ix, e⟩))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun t d => .done ⟨d, Int64.ofBitVec t⟩)).All P :=
  Iff.rfl

theorem callMem_instrEffect (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    (instrEffect k (.regular .W64 .W64 (.call (.mem ⟨some (.reg b), ix, e⟩))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun t d => ({ d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp - Width.W64.bytesv) }.store
        (d.regs.get64 .rsp - Width.W64.bytesv) (w := .W64)
        (Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)).toBitVec
        (fun d' => Effects.done ⟨d', Int64.ofBitVec t⟩)))).All P :=
  Iff.rfl

end Kraken

section Post
variable [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- One model step writing only `rip`, when Kraken's successor changes only the pc (as
`Sim.AluReg.sim_rip`, restated here to keep the import cone small). -/
theorem sim_jmp_rip (hR : R E hints s σ) {pc : BitVec 64}
    (hrun : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := σ.regs.insert .rip pc })
    (hQ : Q s') (hd : s'.data = s.data) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧
      SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun _ => by rw [hd]⟩
  · refine R.of_regs hR (RegsAgree.keep hR.regs (by rw [hd]) (by rw [hd]) (fun q => ?_) ?_)
      (FlagsAgree.keep hR.flags (by rw [hd]) (by rw [hd]) ?_) ⟨?_, hcan⟩ (by rw [hd]) rfl ?_
    · simp only [gprGet?_insert_rip]
    · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip hR.mode _ rfl
  · exact frame_of_regs rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end Post

/-- The register operand of `FF /r` (mod = 11): the target is the 64-bit register. -/
theorem ff_reg_op [SailChoice] {σ : XState} (L : Nat) (pc : BitVec 64) {rex modrm : BitVec 8}
    (hmod : _get_modr_m_mod modrm = 3#2) {tgt : BitVec 64}
    (htg : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_r_m modrm) rex 0#2)) = some tgt)
    (seg : Nat) (hs : (seg == 4 || seg == 5) = false) :
    (x86_operand_from_modr_m_and_sib_bytes .Mode_64bit 0 8 true false seg false
        ((pc + BitVec.ofNat 64 L).setWidth 48) rex (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm)
        0#8 0#3).run σ = .ok (Sail.BitVec.zeroExtend tgt 512, ((0 : Nat) : Int), 0#64) σ :=
  call_ff_reg_op L pc hmod htg seg hs

theorem instrSim_jmpReg : InstrSimFor Enc.enc JmpReg := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨rx, hrex, hbs'⟩ := enc_rr (pre := []) (W := false) (opc := [0xff])
    (rc := Enc.digit 4) (r := Reg.low r .W64)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.branchOp]) hbs
  change bs = [] ++ rx ++ [0xff] ++ [Enc.modrm 3 4 (Enc.regNum r)] at hbs'
  have hrxl := rx_len hrex
  obtain ⟨-, -, -, hB, -, hrx⟩ := rex_rxv hrex
  rw [jmpReg_instrEffect] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hmd3, hreg, hrm⟩ := modrm_fields_any 3 4 (Enc.regNum r) (by decide)
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 := ⟨_, rfl⟩
  have hmb : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      ([] ++ rx ++ [(0xff : UInt8)]).length)]? = some (Enc.modrm 3 4 (Enc.regNum r)).toBitVec := by
    have := hbytes (rx.length + 1) (by rw [hbs']; simp)
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [this]; simp [hbs']
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨[Enc.modrm 3 4 (Enc.regNum r)], by rw [hbs']; simp⟩ hbytes 0 (by simp; omega)
    (fun j hj => hcan j (by rw [hbs']; simp at hj ⊢; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb (Or.inl ⟨rfl, by simp [x86_decode_sib_p, hmd3], rfl⟩) M
    (by simp; omega)
  have hri := regIdx_bit (k := 0#2) r hB
  have htc : Canonical (s.data.regs.get64 r) := by simpa using hC.1
  have hrun := jmp_ff_exec_run (sib := 0#8) hm M 0 (by decide) (by omega)
    (fun j hj => hcan j (by rw [hbs']; simp; omega)) hlck hadr hseg (hreg.trans rfl)
    (ff_reg_op M _ (hmd3.trans rfl) (by rw [hrm, hri.1]; exact hR.regs.1 r))
    (truncate_zeroExtend_512 _) htc
  have hrun' := hfde.trans hrun
  exact sim_jmp_rip hR hrun' hQ rfl (by simp) hC.1

theorem instrSim_jmpMem : InstrSimFor Enc.enc JmpMem := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := []) (W := false)
    (opc := [0xff]) (rc := Enc.digit 4) (tl := []) (b := b) (ix := ix) (e := e)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.branchOp]) hbs
  change AShape _ _ ([] ++ rx ++ [0xff]) 4 b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [jmpMem_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [← hlen] at hl8
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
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
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip hcw (fun j => (bs8[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [hv]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]) htc
  exact sim_jmp_rip hR (hfde.trans hrun) hQ rfl (by simp) hC.1

theorem instrSim_callMem : InstrSimFor Enc.enc CallMem := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix (pre := []) (W := false)
    (opc := [0xff]) (rc := Enc.digit 2) (tl := []) (b := b) (ix := ix) (e := e)
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.branchOp]) hbs
  change AShape _ _ ([] ++ rx ++ [0xff]) 2 b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [callMem_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store64_all hstep
  rw [← hlen] at hl8
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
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
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size8_run hm hrip hcw (fun j => (bs8[j]?.getD 0).toBitVec) hmb seg hs _ _))
    (by rw [hv]; simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]) htc (hR.regs.1 .rsp) hs
  rw [hnext, ← bytesv_W64] at hrun
  exact sim_call_post hR he hwin (hfde.trans hrun) hQ (by simp) hC.1

end KrakenRefinement.Sim.ExtMisc
