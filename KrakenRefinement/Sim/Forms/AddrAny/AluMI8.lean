import KrakenRefinement.Sim.Forms.NarrowMem.AluMI8
import KrakenRefinement.Sim.Lib.AddrAny
import KrakenRefinement.Model.Lib.AddrAnyImm

/-!
# Stage S7: `xor m8, imm8` and `cmp m8, imm8` with any address-size-64 operand

`XorMI8Any`, `CmpMI8Any`: the proofs of `XorMI8`/`CmpMI8` (`Sim/Forms/NarrowMem/AluMI8.lean`) with
the generic operand lemmas `enc_gshape` and `operand_any` (`Sim/Lib/AddrAny.lean`) and the model
run at the immediate length (`alu_ei_mem8_exec_run_k`, `Model/Lib/AddrAnyImm.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.AluImm
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Model.AddrAny

namespace KrakenRefinement.Sim.AddrAny


def XorMI8Any (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 .W8 (.xor (.mem mA) (.imm c))

def CmpMI8Any (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 .W8 (.cmp (.mem mA) (.imm c))

theorem enc_xorMI8Any {L : Labels} {a : Int64} {h : Enc.Hint} {mA : AddrExpr} {c : ConstExpr} :
    Enc.encodeAt L a h (.regular .W64 .W8 (.xor (.mem mA) (.imm c))) =
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM [] false (Enc.digit 6) m [0x80] [[Enc.immFull .W8 c]]) >>=
        Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.aluOp, Enc.rmMod, Enc.opsz]
  cases Enc.memMod .W64 h.disp mA with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, List.nil_append]
    cases Enc.withModRM [] false (Enc.digit 6) m [0x80] [[Enc.immFull .W8 c]] <;> rfl

theorem enc_cmpMI8Any {L : Labels} {a : Int64} {h : Enc.Hint} {mA : AddrExpr} {c : ConstExpr} :
    Enc.encodeAt L a h (.regular .W64 .W8 (.cmp (.mem mA) (.imm c))) =
      (Enc.memMod .W64 h.disp mA >>= fun m =>
        Enc.withModRM [] false (Enc.digit 7) m [0x80] [[Enc.immFull .W8 c]]) >>=
        Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.aluOp, Enc.rmMod, Enc.opsz]
  cases Enc.memMod .W64 h.disp mA with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, List.nil_append]
    cases Enc.withModRM [] false (Enc.digit 7) m [0x80] [[Enc.immFull .W8 c]] <;> rfl

theorem xorMI8Any_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.xor (.mem mA) (.imm c))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun a d' => undefined fun af : Bool =>
        ({ d' with
            status := .from_result (a ^^^ immK8 k c) { cf := false, of := false, af } }.store
          (krAddrAny d'.regs mA
            ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
          (w := .W8) (a ^^^ immK8 k c)
          (fun d'' => .done ⟨d'', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem cmpMI8Any_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.cmp (.mem mA) (.imm c))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun a d' => .done ⟨{ d' with
          status := .from_result (a - immK8 k c) {
            cf := (a - immK8 k c).unsigned != a.unsigned - (immK8 k c).unsigned
            af := ((a - immK8 k c).take 4).unsigned != (a.take 4).unsigned -
              ((immK8 k c).take 4).unsigned,
            of := (a - immK8 k c).signed != a.signed - (immK8 k c).signed } },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl



theorem instrSim_xorMI8Any : InstrSimFor Enc.enc XorMI8Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape enc_xorMI8Any hbs
  change GShape _ _ ([] ++ rx ++ [0x80]) 6 mA T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorMI8Any_instrEffect, immK8_eq (hints := hints) hlen] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  generalize (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hstep hTe
  have hTl : T.length = 1 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 1 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hf0 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n))]? =
      some (((Enc.leBytes v 1)[0]?.getD 0)).toBitVec := by
    have := bytes_tail hXT hbytes 0 (by omega)
    rw [hTe, hXl] at this
    simpa using this
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := alu_ei_mem8_exec_run_k hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hadr hseg hmod3 5
    (fun sr tr => by
      rw [dispatch_80_raw, grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)
    (hea M (bits_of_int 1 3) (by simp; omega) (by rw [hTl]; rfl))
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this)
    (fun j => (bs1[j]?.getD 0).toBitVec) hm0
    (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec) hf0 hf
    (fun σ' => by
      rw [gpr_xor_spec_size1_run, rbAcc_leBytes, BitVec.ofInt_toInt, setWidth_setWidth_8,
        setWidth_setWidth_8])
  rw [rbAccN_ofBytes] at hrun
  generalize BitVec.ofInt (8 * 1) (Int.ofBytes bs1) = A at hrun hstep
  simp only [aluMem8, show (5 == 8 || 5 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    setWidth_setWidth_8] at hrun
  have hlog := hm.log_register_writes
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (rflagsMergeAF f (logicFlags8 (A ^^^ BitVec.ofInt 8 v) f)
          (undefBit σ))).insert .rip (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        mem := wrN 1 σ.mem (@krAddrAny _ s.data.regs mA ⟨(ctxAt Enc.enc hints k).addr,
          (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) (A ^^^ BitVec.ofInt 8 v)
        choiceState := undefNext σ } := by
    rw [hfde.trans hrun, run_bind, write_user_rflags_af_run _ (σ := { σ with
      mem := wrN 1 σ.mem _ (A ^^^ BitVec.ofInt 8 v) }) hf, ← hl']
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [rflagsMergeAF_logicFlags8] at hrun2
  obtain ⟨⟨bs', -⟩, hQ, hC⟩ := store8_all (hstep ((undefBit σ).getLsbD 0))
  rw [← bool_to_bits_getLsbD (undefBit σ)] at hrun2
  exact sim_storeN_flags_rip (n := 1) (by decide) hR he hf false _ _ _ _ false _ hwin hrun2 hQ
    rfl rfl rfl (status_from_result8 _ _) rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_cmpMI8Any : InstrSimFor Enc.enc CmpMI8Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape enc_cmpMI8Any hbs
  change GShape _ _ ([] ++ rx ++ [0x80]) 7 mA T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [cmpMI8Any_instrEffect, immK8_eq (hints := hints) hlen] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  generalize (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hstep hTe
  have hTl : T.length = 1 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 1 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hf0 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n))]? =
      some (((Enc.leBytes v 1)[0]?.getD 0)).toBitVec := by
    have := bytes_tail hXT hbytes 0 (by omega)
    rw [hTe, hXl] at this
    simpa using this
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := alu_ei_mem8_exec_run_k hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hadr hseg hmod3 8
    (fun sr tr => by
      rw [dispatch_80_raw, grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)
    (hea M (bits_of_int 1 3) (by simp; omega) (by rw [hTl]; rfl))
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this)
    (fun j => (bs1[j]?.getD 0).toBitVec) hm0
    (fun j => ((Enc.leBytes v 1)[j]?.getD 0).toBitVec) hf0 hf
    (fun σ' => by
      rw [gpr_sub_spec_size1_run, rbAcc_leBytes, BitVec.ofInt_toInt, setWidth_setWidth_8,
        setWidth_setWidth_8])
  rw [rbAccN_ofBytes] at hrun
  generalize BitVec.ofInt (8 * 1) (Int.ofBytes bs1) = A at hrun hstep
  simp only [aluMem8, show (8 == 8 || 8 == 7) = true from rfl, ↓reduceIte] at hrun
  have hlog := hm.log_register_writes
  have hrun2 : (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with
        regs := (σ.regs.insert .rflags (subFlags8 A (BitVec.ofInt 8 v) f)).insert .rip
          (s.pc.toBitVec + BitVec.ofNat 64 bs.length)
        choiceState := σ.choiceState } := by
    rw [hfde.trans hrun, run_bind, write_user_rflags_run _ hf, subFlags8_eq, rflagsMerge_updFlags,
      ← hl']
    exact write_iptr_run (hcan _ (Nat.le_refl _)) (by rw [get?_insert_ne (by decide)]; exact hlog)
  rw [subFlags8_eq] at hrun2
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_flags_rip hR hf _ _ _ _ _ _ _ hrun2 hQ rfl rfl (cmp_status8 _ _) rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AddrAny
