import KrakenRefinement.Sim.Forms.NarrowMem.OperandIx
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Programs3a20.MovMI32.Sim

/-!
# Stage S2 (`MemIx`): `mov [b + ix + e], imm` at widths 64, 32, 16 and 8

`MovMI64Ix` (`REX.W C7 /0 id`, the imm32 sign-extended), `MovMI32Ix` (`[REX] C7 /0 id`),
`MovMI16Ix` (`66 [REX] C7 /0 iw`) and `MovMI8Ix` (`[REX] C6 /0 ib`), each for every base register,
index (none, or any index register and scale; an `rsp` index has no encoding), displacement,
immediate and hint, at address size 64. The proofs are those of `MovMI64`/`MovMI8`/`MovMI16`
(`NarrowMem/MovMI.lean`) and `MovMI32` (`Programs3a20/MovMI32/Sim.lean`) with the operand lemmas
for either operand (`enc_ashape_ix`, `operand_ix`) and Kraken's address `krAddrIx`, as
`MovStore8`/`MovStore16` (`NarrowMem/MovStore.lean`) have them. `ix = none` repeats the
base+disp forms; the new variants are those with an index register.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Programs3a20.MovMI32

namespace KrakenRefinement.Sim.MemIx

def MovMI64Ix (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 .W64 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem movMI64Ix_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex)
    (e c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c)))
        dat).All P ↔
    (dat.store (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W64)
      ((c.interp! ⟨Host.addrOf k,
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI64Ix : InstrSimFor Enc.enc MovMI64Ix := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0xc7]) 0 b ix e T bs at hsh
  obtain ⟨hTe, hTok⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4
    at hTe
  change Enc.inS 32 (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt = true
    at hTok
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI64Ix_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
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
  have hrun := movmi64_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg hW hmod3 hreg hnr (hea M (by simp; omega)) (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (c.interp! ⟨Host.addrOf k, Host.addrOf k +
        Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) hf
  rw [rbAcc_leBytes, signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hTok,
    ← int64_toBitVec] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_store_rip hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI32Ix (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 .W32 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem movMI32Ix_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex)
    (e c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W32 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c)))
        dat).All P ↔
    (dat.store (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W32)
      ((c.interp! ⟨Host.addrOf k,
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 32)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI32Ix : InstrSimFor Enc.enc MovMI32Ix := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0xc7]) 0 b ix e T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4
    at hTe
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI32Ix_instrEffect] at hstep
  obtain ⟨⟨bs4, hl4⟩, hQ, hC⟩ := Sim.store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl4
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl4
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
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
  have hrun := movmi32_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg hnr (hea M (by simp; omega))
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

def MovMI16Ix (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 .W16 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem movMI16Ix_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex)
    (e c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W16 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c)))
        dat).All P ↔
    (dat.store (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W16)
      ((c.interp! ⟨Host.addrOf k,
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 16)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI16Ix : InstrSimFor Enc.enc MovMI16Ix := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([0x66] ++ rx ++ [0xc7]) 0 b ix e T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt 2
    at hTe
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI16Ix_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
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
  have hrun := movmi16_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg hnr (hea M (by simp; omega))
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

def MovMI8Ix (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W64 .W8 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem movMI8Ix_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex)
    (e c : ConstExpr) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W8 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c)))
        dat).All P ↔
    (dat.store (krAddrIx dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W8)
      ((c.interp! ⟨Host.addrOf k,
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 8)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI8Ix : InstrSimFor Enc.enc MovMI8Ix := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix rfl hbs
  change AShape _ _ ([] ++ rx ++ [0xc6]) 0 b ix e T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp! ⟨Host.addrOf k,
      Host.addrOf k + Int64.ofNat bs.length⟩).toInt 1
    at hTe
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI8Ix_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store8_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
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
  have hrun := movmi8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg hmod3 hreg hnr (hea M (by simp; omega))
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

end KrakenRefinement.Sim.MemIx
