import KrakenRefinement.Sim.Forms.MemIx.Mov32Xor
import KrakenRefinement.Sim.Lib.AddrAny

/-!
# Stage S7: `mov r32, m`, `mov m, r32` and `xor m, r64` with any address-size-64 operand

`MovLoad32Any`, `MovStore32Any`, `XorMR64Any`: the proofs of `MovLoad32Ix`, `MovStore32Ix`, `XorMR64Ix` (`Sim/Forms/MemIx/Mov32Xor.lean`) with the generic
operand lemmas `enc_gshape` and `operand_any` (`Sim/Lib/AddrAny.lean`) in place of
`enc_ashape_ix` and `operand_ix`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.MemAlu
open KrakenRefinement.Model.Addr32 KrakenRefinement.Model.MemIx
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.MemAlu
open KrakenRefinement.Sim.MemIx KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny

def MovLoad32Any (i : Instr) : Prop :=
  ∃ d mA, i = .regular .W64 .W32 (.mov (.reg (.low d .W32))
    (.regOrMem (.mem mA)))

theorem movLoad32Any_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.reg (.low d .W32))
        (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W32
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.zeroExtend 64) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem instrSim_movLoad32Any : InstrSimFor Enc.enc MovLoad32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x8b]) (Enc.regNum d) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movLoad32Any_instrEffect] at hstep
  obtain ⟨bsm, hlm, hQ, hC⟩ := load32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hlm
  rw [← hlen] at hcw hmb hQ hC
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
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := mov_load32_pf_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M 0#3 (by simp; omega) rfl)
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj)
  rw [hreg, hri.1, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

def MovStore32Any (i : Instr) : Prop :=
  ∃ r mA, i = .regular .W64 .W32 (.mov (.mem mA)
    (.regOrMem (.reg (.low r .W32))))

theorem movStore32Any_instrEffect [Host] (k : Nat) (r : Reg64) (mA : AddrExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.mem mA)
        (.regOrMem (.reg (.low r .W32))))) dat).All P ↔
    (dat.store (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W32) ((dat.regs.get64 r).setWidth 32) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low32]; exact Iff.rfl

theorem instrSim_movStore32Any : InstrSimFor Enc.enc MovStore32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x89]) (Enc.regNum r) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore32Any_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov_store32_pf_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M 0#3 (by simp; omega) rfl)
    (fun j hj => hcw j (by omega)) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 4) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def XorMR64Any (i : Instr) : Prop :=
  ∃ r mA, i = .regular .W64 .W64 (.xor (.mem mA)
    (.regOrMem (.reg (.low r .W64))))

theorem xorMR64Any_instrEffect [Host] (k : Nat) (r : Reg64) (mA : AddrExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.xor (.mem mA)
        (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun af : Bool =>
        ({ d' with
            status := .from_result (a ^^^ d'.regs.get (.low r .W64))
              { cf := false, of := false, af } }.store
          (krAddrAny d'.regs mA
            ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
          (w := .W64) (a ^^^ d'.regs.get (.low r .W64))
          (fun d'' =>
            .done ⟨d'', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem instrSim_xorMR64Any : InstrSimFor Enc.enc XorMR64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0x31]) (Enc.regNum r) mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorMR64Any_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  have hwin := mem_of_loadBytesN hl8
  rw [← hlen] at hcw hmb hwin hstep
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
    hW hmod3 (by decide) 5 rfl rfl (dispatch_31_lck hlck · · _ _ _) (hea M 0#3 (by simp; omega) rfl)
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hB) hspec
  generalize hadE : @krAddrAny _ s.data.regs mA _ = ad at hrun
  have hadE' : krAddrAny s.data.regs mA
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

end KrakenRefinement.Sim.AddrAny
