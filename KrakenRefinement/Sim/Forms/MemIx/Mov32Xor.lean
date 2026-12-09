import KrakenRefinement.Sim.Forms.Addr32.Load
import KrakenRefinement.Sim.Forms.Addr32.Store
import KrakenRefinement.Sim.Forms.Addr32.Xor
import KrakenRefinement.Model.Forms.MemIx.Run

/-!
# Stage S2 (`MemIx`): `mov r32, [b + ix + e]`, `mov [b + ix + e], r32`, `xor [b + ix + e], r64`

`MovLoad32Ix` (`[REX] 8B /r`), `MovStore32Ix` (`[REX] 89 /r`) and `XorMR64Ix` (`REX.W 31 /r`) at
address size 64, for every register, base, index (none, or any index register and scale; an
`rsp` index has no encoding), displacement and hint. The proofs are those of the address-size-32
forms `MovLoad32A`, `MovStore32A`, `XorMR64A` (`Sim/Forms/Addr32/`) without the `67` prefix:
the operand lemmas for either operand (`enc_ashape_ix`, `operand_ix`) at Kraken's address
`krAddrIx`, the decode `decode_one`, and the model runs of `Model/Forms/MemIx/Run.lean`. Kraken's
`xor` outcome with the model's AF draw is the one simulated. `ix = none` repeats the base+disp
forms `MovLoad32`, `MovStore32`, `XorMR64`; the new variants are those with an index register.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemAlu
open KrakenRefinement.Model.Addr32 KrakenRefinement.Model.MemIx
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.MemAlu

namespace KrakenRefinement.Sim.MemIx

def MovLoad32Ix (i : Instr) : Prop :=
  ∃ d b ix e, i = .regular .W64 .W32 (.mov (.reg (.low d .W32))
    (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))

theorem movLoad32Ix_instrEffect [Host] (k : Nat) (d b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.reg (.low d .W32))
        (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W32
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.zeroExtend 64) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem instrSim_movLoad32Ix : InstrSimFor Enc.enc MovLoad32Ix := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0x8b]) (Enc.regNum d) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movLoad32Ix_instrEffect] at hstep
  obtain ⟨bsm, hlm, hQ, hC⟩ := load32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hlm
  rw [← hlen] at hcw hmb hQ hC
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
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := mov_load32_pf_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj)
  rw [hreg, hri.1, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

def MovStore32Ix (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 .W32 (.mov (.mem ⟨some (.reg b), ix, e⟩)
    (.regOrMem (.reg (.low r .W32))))

theorem movStore32Ix_instrEffect [Host] (k : Nat) (r b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.mem ⟨some (.reg b), ix, e⟩)
        (.regOrMem (.reg (.low r .W32))))) dat).All P ↔
    (dat.store (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W32) ((dat.regs.get64 r).setWidth 32) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low32]; exact Iff.rfl

theorem instrSim_movStore32Ix : InstrSimFor Enc.enc MovStore32Ix := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0x89]) (Enc.regNum r) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore32Ix_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov_store32_pf_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 4) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def XorMR64Ix (i : Instr) : Prop :=
  ∃ r b ix e, i = .regular .W64 .W64 (.xor (.mem ⟨some (.reg b), ix, e⟩)
    (.regOrMem (.reg (.low r .W64))))

theorem xorMR64Ix_instrEffect [Host] (k : Nat) (r b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.xor (.mem ⟨some (.reg b), ix, e⟩)
        (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun af : Bool =>
        ({ d' with
            status := .from_result (a ^^^ d'.regs.get (.low r .W64))
              { cf := false, of := false, af } }.store
          (krAddrIx d'.regs b ix e
            ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
          (w := .W64) (a ^^^ d'.regs.get (.low r .W64))
          (fun d'' =>
            .done ⟨d'', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem instrSim_xorMR64Ix : InstrSimFor Enc.enc XorMR64Ix := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0x31]) (Enc.regNum r) b ix e T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorMR64Ix_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  have hwin := mem_of_loadBytesN hl8
  rw [← hlen] at hcw hmb hwin hstep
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
  have hri := regIdx_bit (k := 2#2) r hRb
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = A at hv hstep
  have hB := hR.regs.1 r
  generalize s.data.regs.get64 r = B at hstep hB
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8)
      B f).run σ' = .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    rw [hv]; simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  have hrun := alu_eg_mem_pf_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 5 rfl rfl (dispatch_31_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hB) hspec
  generalize hadE : @krAddrIx _ s.data.regs b ix e _ = ad at hrun
  have hadE' : krAddrIx s.data.regs b ix e
      ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ = ad := hadE
  rw [hadE'] at hwin hstep
  have hlog : ({ σ with mem := wr64 σ.mem ad (A ^^^ B) } : XState).regs.get?
      .log_register_writes = some false := hm.log_register_writes
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (rflagsMergeAF f (logicFlags (A ^^^ B) f)
          (undefBit σ))).insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        mem := wr64 σ.mem ad (A ^^^ B)
        choiceState := undefNext σ } := by
    rw [hfde.trans hrun, run_bind, write_user_rflags_af_run _
      (σ := { σ with mem := wr64 σ.mem ad (A ^^^ B) }) hf, hl']
    exact write_iptr_run (hcan _ (by omega)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [rflagsMergeAF_logicFlags] at hrun2
  obtain ⟨⟨bs8', -⟩, hQ, hC⟩ := store64_all (hstep ((undefBit σ).getLsbD 0))
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun2
  exact sim_store_flags_rip hR he hf false _ _ _ _ false _ hwin hrun2 hQ rfl rfl rfl
    (status_from_result _ _) rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.MemIx
