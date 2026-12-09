import KrakenRefinement.Sim.Forms.NarrowMem.OperandIx
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Sim.Forms.AluImm.AluRI8
import KrakenRefinement.Model.Forms.NarrowMem.Alu8

/-!
# B4 `NarrowMem`: `xor byte [b + ix + e], imm8` and `cmp byte [b + ix + e], imm8`

`XorMI8` (`[REX] 80 /6 ib`) and `CmpMI8` (`[REX] 80 /7 ib`), for every base, index (none, or any
index register and scale), displacement, immediate and hint. `xor`: Kraken loads the byte, xors,
sets the status with AF undefined (demonic) and stores the byte back; the model draws AF from
its choice source, and Kraken's outcome with that AF is the one simulated. `cmp`: both sides set
all six flags of the 8-bit subtraction and write no memory.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.NarrowMem

def XorMI8 (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 .W8 (.xor (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

def CmpMI8 (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 .W8 (.cmp (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem enc_xorMI8 {L : Labels} {a : Int64} {h : Enc.Hint} {b : Reg64}
    {ix : Option AddrIndex} {e c : ConstExpr} :
    Enc.encodeAt L a h (.regular .W64 .W8 (.xor (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM [] false (Enc.digit 6) m [0x80] [[Enc.immFull .W8 c]]) >>=
        Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.aluOp, Enc.rmMod, Enc.opsz]
  cases Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, List.nil_append]
    cases Enc.withModRM [] false (Enc.digit 6) m [0x80] [[Enc.immFull .W8 c]] <;> rfl

theorem enc_cmpMI8 {L : Labels} {a : Int64} {h : Enc.Hint} {b : Reg64}
    {ix : Option AddrIndex} {e c : ConstExpr} :
    Enc.encodeAt L a h (.regular .W64 .W8 (.cmp (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM [] false (Enc.digit 7) m [0x80] [[Enc.immFull .W8 c]]) >>=
        Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.aluOp, Enc.rmMod, Enc.opsz]
  cases Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, List.nil_append]
    cases Enc.withModRM [] false (Enc.digit 7) m [0x80] [[Enc.immFull .W8 c]] <;> rfl

theorem xorMI8_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex)
    (e c : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.xor (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun a d' => undefined fun af : Bool =>
        ({ d' with
            status := .from_result (a ^^^ immK8 k c) { cf := false, of := false, af } }.store
          (krAddrIx d'.regs b ix e
            ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
          (w := .W8) (a ^^^ immK8 k c)
          (fun d'' => .done ⟨d'', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem cmpMI8_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex)
    (e c : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.cmp (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) dat).All P ↔
    (dat.load (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun a d' => .done ⟨{ d' with
          status := .from_result (a - immK8 k c) {
            cf := (a - immK8 k c).unsigned != a.unsigned - (immK8 k c).unsigned
            af := ((a - immK8 k c).take 4).unsigned != (a.take 4).unsigned -
              ((immK8 k c).take 4).unsigned,
            of := (a - immK8 k c).signed != a.signed - (immK8 k c).signed } },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

/-- Kraken's 8-bit `cmp` status, in the Boolean form of `subFlags8`. -/
theorem cmp_status8 (a b : BitVec 8) :
    StatusFlags.from_result (a - b) {
      cf := (a - b).unsigned != a.unsigned - b.unsigned
      af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned,
      of := (a - b).signed != a.signed - b.signed } =
    ⟨((a - b).toNat : Int) != (a.toNat : Int) - b.toNat, bitCount ((a - b).toNat % 256) % 2 == 0,
      (((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
        ((b.toNat % 16 : Nat) : Int),
      a - b == 0, (a - b).msb, (a - b).toInt != a.toInt - b.toInt⟩ := by
  rw [status_from_result8]
  simp only [BitVec.unsigned, BitVec.signed, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]

theorem subFlags8_eq (a b : BitVec 8) (f : BitVec 32) : subFlags8 a b f = updFlags f
    (bool_to_bits (((a - b).toNat : Int) != (a.toNat : Int) - b.toNat))
    (bool_to_bits (bitCount ((a - b).toNat % 256) % 2 == 0))
    (bool_to_bits ((((a - b).toNat % 16 : Nat) : Int) != ((a.toNat % 16 : Nat) : Int) -
        ((b.toNat % 16 : Nat) : Int)))
    (bool_to_bits (a - b == 0)) (bool_to_bits (a - b).msb)
    (bool_to_bits ((a - b).toInt != a.toInt - b.toInt)) := rfl

theorem instrSim_xorMI8 : InstrSimFor Enc.enc XorMI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix enc_xorMI8 hbs
  change AShape _ _ ([] ++ rx ++ [0x80]) 6 b ix e T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorMI8_instrEffect, immK8_eq (hints := hints) hlen] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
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
  have hrun := alu_ei_mem8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hadr hseg hmod3 hnr 5
    (fun sr tr => by
      rw [dispatch_80_raw, grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)
    (hea M (by simp; omega))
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
        mem := wrN 1 σ.mem (@krAddrIx _ s.data.regs b ix e ⟨(ctxAt Enc.enc hints k).addr,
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

theorem instrSim_cmpMI8 : InstrSimFor Enc.enc CmpMI8 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix enc_cmpMI8 hbs
  change AShape _ _ ([] ++ rx ++ [0x80]) 7 b ix e T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [cmpMI8_instrEffect, immK8_eq (hints := hints) hlen] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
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
  have hrun := alu_ei_mem8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hadr hseg hmod3 hnr 8
    (fun sr tr => by
      rw [dispatch_80_raw, grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]; rfl)
    (hea M (by simp; omega))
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

end KrakenRefinement.Sim.NarrowMem
