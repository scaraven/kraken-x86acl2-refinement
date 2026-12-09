import KrakenRefinement.Sim.Forms.MemIx.MovMI
import KrakenRefinement.Sim.Lib.AddrAny
import KrakenRefinement.Model.Lib.AddrAnyImm

/-!
# Stage S7: `mov m, imm` at widths 64, 32, 16 and 8 with any address-size-64 operand

`MovMI64Any`, `MovMI32Any`, `MovMI16Any`, `MovMI8Any`: the proofs of the `MemIx` forms
(`Sim/Forms/MemIx/MovMI.lean`) with the generic operand lemmas `enc_gshape` and `operand_any`
(`Sim/Lib/AddrAny.lean`), and the model runs at the immediate length (`Model/Lib/AddrAnyImm.lean`):
a rip-relative operand is relative to the end of the instruction, after the immediate.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Programs3a20.MovMI32
open KrakenRefinement.Sim.MemIx KrakenRefinement.Sim.NarrowMem KrakenRefinement.Model.AddrAny

namespace KrakenRefinement.Sim.AddrAny


def MovMI64Any (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 .W64 (.mov (.mem mA) (.imm c))

theorem movMI64Any_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.mov (.mem mA) (.imm c)))
        dat).All P ↔
    (dat.store (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W64)
      ((c.interp! ⟨Host.addrOf k,
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI64Any : InstrSimFor Enc.enc MovMI64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0xc7]) 0 mA T bs at hsh
  obtain ⟨hTe, hTok⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4
    at hTe
  change Enc.inS 32 (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt = true
    at hTok
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI64Any_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  obtain ⟨y, rfl, hy1, hy2⟩ :
      ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F := by
    rcases hrx with rfl | h
    · simp [rxv] at hW; exact absurd hW (by decide)
    · exact h
  have hTl : T.length = 4 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = 3 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 4 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    (Or.inr ⟨y, rfl, hy1, hy2⟩) ⟨t, ht⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi64_exec_run_k hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg hW hmod3 hreg (hea M (bits_of_int 4 3) (by simp; omega) (by rw [hTl]; rfl)) (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) hf
  rw [rbAcc_leBytes, signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hTok,
    ← int64_toBitVec] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_store_rip hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI32Any (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 .W32 (.mov (.mem mA) (.imm c))

theorem movMI32Any_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.mem mA) (.imm c)))
        dat).All P ↔
    (dat.store (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W32)
      ((c.interp! ⟨Host.addrOf k,
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 32)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI32Any : InstrSimFor Enc.enc MovMI32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0xc7]) 0 mA T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4
    at hTe
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI32Any_instrEffect] at hstep
  obtain ⟨⟨bs4, hl4⟩, hQ, hC⟩ := Sim.store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl4
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl4
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hTl : T.length = 4 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 4 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi32_exec_run_k hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg (hea M (bits_of_int 4 3) (by simp; omega) (by rw [hTl]; rfl))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 4) (c.interp! ⟨Host.addrOf k, Host.addrOf k +
      Int64.ofNat bs.length⟩).toInt : BitVec (8 * 4)) =
      ((c.interp! ⟨Host.addrOf k, Host.addrOf k +
      Int64.ofNat bs.length⟩).toBitVec.truncate 32 : BitVec 32) := by
    rw [int64_toBitVec, truncate_ofInt64_32]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 4) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI16Any (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 .W16 (.mov (.mem mA) (.imm c))

theorem movMI16Any_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W16 (.mov (.mem mA) (.imm c)))
        dat).All P ↔
    (dat.store (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W16)
      ((c.interp! ⟨Host.addrOf k,
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 16)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI16Any : InstrSimFor Enc.enc MovMI16Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([0x66] ++ rx ++ [0xc7]) 0 mA T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt 2
    at hTe
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI16Any_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hTl : T.length = 2 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 2 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : ∀ j < 2, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 2)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi16_exec_run_k hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg (hea M (bits_of_int 2 3) (by simp; omega) (by rw [hTl]; rfl))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 2)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 2) (c.interp! ⟨Host.addrOf k, Host.addrOf k +
      Int64.ofNat bs.length⟩).toInt : BitVec (8 * 2)) =
      ((c.interp! ⟨Host.addrOf k, Host.addrOf k +
      Int64.ofNat bs.length⟩).toBitVec.truncate 16 : BitVec 16) := by
    rw [int64_toBitVec, truncate_ofInt64_16]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 2) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI8Any (i : Instr) : Prop :=
  ∃ mA c, i = .regular .W64 .W8 (.mov (.mem mA) (.imm c))

theorem movMI8Any_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.mov (.mem mA) (.imm c)))
        dat).All P ↔
    (dat.store (krAddrAny dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W8)
      ((c.interp! ⟨Host.addrOf k,
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 8)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI8Any : InstrSimFor Enc.enc MovMI8Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape rfl hbs
  change GShape _ _ ([] ++ rx ++ [0xc6]) 0 mA T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt 1
    at hTe
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI8Any_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store8_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hTl : T.length = 1 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 1 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n))]? =
      some ((((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 1)[0]?.getD 0)).toBitVec) := by
    have := bytes_tail hXT hbytes 0 (by omega)
    rw [hTe, hXl] at this
    simpa using this
  have hrun := movmi8_exec_run_k hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg hmod3 hreg (hea M (bits_of_int 1 3) (by simp; omega) (by rw [hTl]; rfl))
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this)
    (fun j => (((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 1)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 1) (c.interp! ⟨Host.addrOf k, Host.addrOf k +
      Int64.ofNat bs.length⟩).toInt : BitVec (8 * 1)) =
      ((c.interp! ⟨Host.addrOf k, Host.addrOf k +
      Int64.ofNat bs.length⟩).toBitVec.truncate 8 : BitVec 8) := by
    rw [int64_toBitVec, truncate_ofInt64_8]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 1) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AddrAny
