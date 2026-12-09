import KrakenRefinement.Sim.Forms.Addr32.MovMI
import KrakenRefinement.Sim.Forms.Addr32.Alu8
import KrakenRefinement.Sim.Lib.AddrAny32

/-!
# Stage S7 (pass 4): `mov m, imm` and `xor`/`cmp m8, imm8` at address size 32 with any operand

The B-3 forms of `Sim/Forms/Addr32/MovMI.lean` and `Alu8.lean` (an immediate after the displacement;
it does not enter the address, which is never rip-relative here), each `…A` restated as `…AAny`:
`[m]` any operand `mA : AddrExpr` with a base register or none (absolute `[disp32]`, index-only
`[x*s + disp32]`), at address size 32. Each proof is the base-register proof of the source with
three swaps: `enc_gshape32` for `enc_ashape_ix32`, `operand_any32` for `opAt_p4 (operand_ix …)` +
`krAddrIx32_eq`, `gshape_split` for `cshape_split` (`Sim/Lib/AddrAny32.lean`). A `rip` base is in no
predicate here (the base is `Option Reg64`: eip-relative has no encoding, `memMod .W32` refuses it);
an `rsp` index satisfies the predicates and is covered only vacuously through `Encodable`; Kraken's
address is `krAddrAny32`, its own `AddrExpr.interp` at `.W32`, zero-extended.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Model.AluImm KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem Sail
open Sail.ConcurrencyInterfaceV1 Out Out.Functions KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Sim.AddrAny

/-! ## From `Sim/Forms/Addr32/MovMI.lean` -/

def MovMI64AAny (i : Instr) : Prop :=
  ∃ bo ix e c, i = .regular .W32 .W64 (.mov (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.imm c))

theorem movMI64AAny_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.mov (.mem mA) (.imm c))) dat).All P ↔
    (dat.store (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W64)
      ((cvOf c k (Host.layout.instrSize k)).toBitVec.truncate 64)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI64AAny : InstrSimFor Enc.enc MovMI64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, c, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xc7]) 0 _ T bs at hsh
  obtain ⟨hTe, hTok⟩ := tail_num hT
  change T = Enc.leBytes (cvOf c k bs.length).toInt 4 at hTe
  change Enc.inS 32 (cvOf c k bs.length).toInt = true at hTok
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI64AAny_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hTl : T.length = 4 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨y, rfl, hy1, hy2⟩ :
      ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F := by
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
      BitVec.ofNat 64 j)]? =
      some ((((Enc.leBytes (cvOf c k bs.length).toInt 4)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi67_64_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg hW hmod3 hreg hnr (hea M (by simp; omega))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (cvOf c k bs.length).toInt 4)[j]?.getD 0)).toBitVec) hf
  rw [rbAcc_leBytes, signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hTok,
    ← int64_toBitVec] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 8) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI32AAny (i : Instr) : Prop :=
  ∃ bo ix e c, i = .regular .W32 .W32 (.mov (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.imm c))

theorem movMI32AAny_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W32 (.mov (.mem mA) (.imm c))) dat).All P ↔
    (dat.store (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W32)
      ((cvOf c k (Host.layout.instrSize k)).toBitVec.truncate 32)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI32AAny : InstrSimFor Enc.enc MovMI32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, c, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xc7]) 0 _ T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (cvOf c k bs.length).toInt 4 at hTe

  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI32AAny_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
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
      BitVec.ofNat 64 j)]? =
      some ((((Enc.leBytes (cvOf c k bs.length).toInt 4)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi67_32_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg hnr (hea M (by simp; omega))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (cvOf c k bs.length).toInt 4)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 4) (cvOf c k bs.length).toInt : BitVec (8 * 4)) =
      ((cvOf c k bs.length).toBitVec.truncate 32 : BitVec 32) := by
    rw [int64_toBitVec, Programs3a20.MovMI32.truncate_ofInt64_32]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 4) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI16AAny (i : Instr) : Prop :=
  ∃ bo ix e c, i = .regular .W32 .W16 (.mov (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.imm c))

theorem movMI16AAny_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W16 (.mov (.mem mA) (.imm c))) dat).All P ↔
    (dat.store (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W16)
      ((cvOf c k (Host.layout.instrSize k)).toBitVec.truncate 16)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI16AAny : InstrSimFor Enc.enc MovMI16AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, c, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [0x66] ++ rx ++ [0xc7]) 0 _ T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (cvOf c k bs.length).toInt 2 at hTe

  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI16AAny_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hTl : T.length = 2 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 2 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ :=
    decode_one32 hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hf : ∀ j < 2, σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n) +
      BitVec.ofNat 64 j)]? =
      some ((((Enc.leBytes (cvOf c k bs.length).toInt 2)[j]?.getD 0)).toBitVec) := by
    intro j hj
    have := bytes_tail hXT hbytes j (by omega)
    rw [hTe, hXl] at this
    exact this
  have hrun := movmi67_16_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg (by simpa using hopr) hW hmod3 hreg hnr (hea M (by simp; omega))
    (fun j hj => hcw j (by omega))
    (fun j => (((Enc.leBytes (cvOf c k bs.length).toInt 2)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 2) (cvOf c k bs.length).toInt : BitVec (8 * 2)) =
      ((cvOf c k bs.length).toBitVec.truncate 16 : BitVec 16) := by
    rw [int64_toBitVec, truncate_ofInt64_16]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 2) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovMI8AAny (i : Instr) : Prop :=
  ∃ bo ix e c, i = .regular .W32 .W8 (.mov (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.imm c))

theorem movMI8AAny_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W8 (.mov (.mem mA) (.imm c))) dat).All P ↔
    (dat.store (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) (w := .W8)
      ((cvOf c k (Host.layout.instrSize k)).toBitVec.truncate 8)
      (fun d' => .done ⟨d', Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movMI8AAny : InstrSimFor Enc.enc MovMI8AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, c, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0xc6]) 0 _ T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  change T = Enc.leBytes (cvOf c k bs.length).toInt 1 at hTe

  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movMI8AAny_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store8_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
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
      some ((((Enc.leBytes (cvOf c k bs.length).toInt 1)[0]?.getD 0)).toBitVec) := by
    have := bytes_tail hXT hbytes 0 (by omega)
    rw [hTe, hXl] at this
    simpa using this
  have hrun := movmi67_8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hlck
    hadr hseg hmod3 hreg hnr (hea M (by simp; omega))
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this)
    (fun j => (((Enc.leBytes (cvOf c k bs.length).toInt 1)[j]?.getD 0)).toBitVec) hf
  have hv : (BitVec.ofInt (8 * 1) (cvOf c k bs.length).toInt : BitVec (8 * 1)) =
      ((cvOf c k bs.length).toBitVec.truncate 8 : BitVec 8) := by
    rw [int64_toBitVec, truncate_ofInt64_8]
  rw [rbAcc_leBytes, hv] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 1) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-! ## From `Sim/Forms/Addr32/Alu8.lean` -/

def XorMI8AAny (i : Instr) : Prop :=
  ∃ bo ix e c, i = .regular .W32 .W8 (.xor (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.imm c))

def CmpMI8AAny (i : Instr) : Prop :=
  ∃ bo ix e c, i = .regular .W32 .W8 (.cmp (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.imm c))

theorem enc_xorMI8AAny {L : Labels} {a : Int64} {h : Enc.Hint} {mA : AddrExpr}
    {c : ConstExpr} :
    Enc.encodeAt L a h (.regular .W32 .W8 (.xor (.mem mA) (.imm c))) =
      (Enc.memMod .W32 h.disp mA >>= fun m =>
        Enc.withModRM [] false (Enc.digit 6) m [0x80] [[Enc.immFull .W8 c]]) >>=
        Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.aluOp, Enc.rmMod, Enc.opsz]
  cases Enc.memMod .W32 h.disp mA with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, List.nil_append]
    cases Enc.withModRM [] false (Enc.digit 6) m [0x80] [[Enc.immFull .W8 c]] <;> rfl

theorem enc_cmpMI8AAny {L : Labels} {a : Int64} {h : Enc.Hint} {mA : AddrExpr}
    {c : ConstExpr} :
    Enc.encodeAt L a h (.regular .W32 .W8 (.cmp (.mem mA) (.imm c))) =
      (Enc.memMod .W32 h.disp mA >>= fun m =>
        Enc.withModRM [] false (Enc.digit 7) m [0x80] [[Enc.immFull .W8 c]]) >>=
        Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.aluOp, Enc.rmMod, Enc.opsz]
  cases Enc.memMod .W32 h.disp mA with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, List.nil_append]
    cases Enc.withModRM [] false (Enc.digit 7) m [0x80] [[Enc.immFull .W8 c]] <;> rfl

theorem xorMI8AAny_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W8 (.xor (.mem mA) (.imm c))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun a d' => undefined fun af : Bool =>
        ({ d' with
            status := .from_result (a ^^^ immK8 k c) { cf := false, of := false, af } }.store
          (krAddrAny32 d'.regs mA
            ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
          (w := .W8) (a ^^^ immK8 k c)
          (fun d'' =>
            .done ⟨d'', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem cmpMI8AAny_instrEffect [Host] (k : Nat) (mA : AddrExpr) (c : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W8 (.cmp (.mem mA) (.imm c))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun a d' => .done ⟨{ d' with
          status := .from_result (a - immK8 k c) {
            cf := (a - immK8 k c).unsigned != a.unsigned - (immK8 k c).unsigned
            af := ((a - immK8 k c).take 4).unsigned != (a.take 4).unsigned -
              ((immK8 k c).take 4).unsigned,
            of := (a - immK8 k c).signed != a.signed - (immK8 k c).signed } },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_xorMI8AAny : InstrSimFor Enc.enc XorMI8AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, c, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 enc_xorMI8AAny hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x80]) 6 _ T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorMI8AAny_instrEffect, immK8_eq (hints := hints) hlen] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hwin := mem_of_loadBytesN hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  generalize (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hstep hTe
  have hTl : T.length = 1 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 1 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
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
  have hrun := alu67_ei_mem8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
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
        mem := wrN 1 σ.mem (@krAddrAny32 _ s.data.regs mA ⟨(ctxAt Enc.enc hints k).addr,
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

theorem instrSim_cmpMI8AAny : InstrSimFor Enc.enc CmpMI8AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨bo, ix, e, c, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 enc_cmpMI8AAny hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x80]) 7 _ T bs at hsh
  obtain ⟨hTe, -⟩ := tail_num hT
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [cmpMI8AAny_instrEffect, immK8_eq (hints := hints) hlen] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  generalize (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt = v at hstep hTe
  have hTl : T.length = 1 := by rw [hTe]; simp
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT; simp at this hl; omega
  have hl' : bs.length = M + n + 1 := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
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
  have hrun := alu67_ei_mem8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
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

end KrakenRefinement.Sim.AddrAny
