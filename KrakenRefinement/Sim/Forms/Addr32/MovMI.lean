import KrakenRefinement.Sim.Forms.Addr32.Decode
import KrakenRefinement.Sim.Forms.NarrowMem.MovMI
import KrakenRefinement.Sim.Forms.NarrowMem.MemN
import KrakenRefinement.Sim.Lib.Store32
import KrakenRefinement.Programs3a20.MovMI32.Sim
import KrakenRefinement.Model.Forms.Addr32.MovMI

/-!
# Address size 32: `mov [b + ix + e], imm` (`67 [66] [REX] C6/C7 /0 imm`)

`MovMI64A` (`REX.W C7 /0 id`, the imm32 sign-extended), `MovMI32A` (`C7 /0 id`), `MovMI16A`
(`66 C7 /0 iw`) and `MovMI8A` (`C6 /0 ib`): Kraken stores the immediate at its address-size-32
address `krAddrIx32`; the model stores it at the effective address at `p4 = true`, the same address
(`krAddrIx32_eq`). For every base, index (none, or any index register and scale), displacement,
immediate and hint. The address-64 forms (`Sim/Forms/NarrowMem/MovMI.lean`,
`Programs3a20/MovMI32/Sim.lean`) take no index register; these do.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Addr32

def MovMI64A (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W32 .W64 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem movMI64A_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) dat).All P ↔
    (dat.store (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W64)
      ((c.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 64)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI64A : InstrSimFor Enc.enc MovMI64A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0xc7]) 0 b ix _ T bs at hsh
  obtain ⟨hTe, hTok⟩ := tail_num hT
  change T = Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4 at hTe
  change Enc.inS 32 (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt = true at hTok
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI64A_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hTl : T.length = 4 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨y, rfl, hy1, hy2⟩ : ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F := by
    rcases hrx with rfl | h
    · simp [rxv] at hW; exact absurd hW (by decide)
    · exact h
  obtain ⟨M, hM⟩ : ∃ M, M = 4 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 4 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    (Or.inr ⟨y, rfl, hy1, hy2⟩) ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((((Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi67_64_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg hW hmod3 hreg hnr (hea M (by simp; omega))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) hf
  rw [rbAcc_leBytes, signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hTok,
    ← int64_toBitVec] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 8) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI32A (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W32 .W32 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem movMI32A_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W32 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) dat).All P ↔
    (dat.store (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W32)
      ((c.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 32)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI32A : InstrSimFor Enc.enc MovMI32A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0xc7]) 0 b ix _ T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4 at hTe

  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI32A_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hTl : T.length = 4 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 4 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : ∀ j < 4, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((((Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi67_32_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg hnr (hea M (by simp; omega))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 4)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 4) (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt : BitVec (8 * 4)) =
      ((c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toBitVec.truncate 32 : BitVec 32) := by
    rw [int64_toBitVec, Programs3a20.MovMI32.truncate_ofInt64_32]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 4) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI16A (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W32 .W16 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem movMI16A_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W16 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) dat).All P ↔
    (dat.store (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W16)
      ((c.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 16)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI16A : InstrSimFor Enc.enc MovMI16A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [0x66] ++ rx ++ [0xc7]) 0 b ix _ T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 2 at hTe

  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI16A_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hTl : T.length = 2 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 2 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : ∀ j < 2, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? = some ((((Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 2)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi67_16_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg hnr (hea M (by simp; omega))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 2)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 2) (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt : BitVec (8 * 2)) =
      ((c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toBitVec.truncate 16 : BitVec 16) := by
    rw [int64_toBitVec, truncate_ofInt64_16]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 2) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI8A (i : Instr) : Prop :=
  ∃ b ix e c, i = .regular .W32 .W8 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))

theorem movMI8A_instrEffect [Host] (k : Nat) (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W8 (.mov (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) dat).All P ↔
    (dat.store (krAddrIx32 dat.regs b ix e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W8)
      ((c.interp ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.truncate 8)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI8A : InstrSimFor Enc.enc MovMI8A := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_ashape_ix32 rfl hbs
  change AShape _ _ ([0x67] ++ [] ++ rx ++ [0xc6]) 0 b ix _ T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 1 at hTe

  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI8A_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store8_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    opAt_p4 (operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1)
  rw [← krAddrIx32_eq] at hea
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hTl : T.length = 1 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 1 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n))]? =
      some ((((Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 1)[0]?.getD 0)).toBitVec) := by
    have := bytes_tail hXT hbytes 0 (by omega)
    rw [hTe, hXl] at this
    simpa using this
  have hrun := movmi67_8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg hmod3 hreg hnr (hea M (by simp; omega))
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this)
    (fun j => (((Enc.leBytes (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt 1)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 1) (c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toInt : BitVec (8 * 1)) =
      ((c.interp ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩).toBitVec.truncate 8 : BitVec 8) := by
    rw [int64_toBitVec, truncate_ofInt64_8]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 1) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.Addr32
