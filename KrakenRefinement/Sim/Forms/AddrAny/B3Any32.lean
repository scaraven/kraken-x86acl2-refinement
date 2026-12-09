import KrakenRefinement.Sim.Forms.Addr32.Load
import KrakenRefinement.Sim.Forms.Addr32.Store
import KrakenRefinement.Sim.Forms.Addr32.Lea
import KrakenRefinement.Sim.Forms.Addr32.Xor
import KrakenRefinement.Sim.Forms.Addr32.Movzx
import KrakenRefinement.Sim.Lib.AddrAny32

/-!
# Stage S7 (pass 4): the B-3 load, store, `lea`, `xor` and `movzx` forms at address size 32 with any
operand

The B-3 forms of `Sim/Forms/Addr32/` (`Load`, `Store`, `Lea`, `Xor`, `Movzx`), each `…A` restated as
`…AAny`: `[m]` any operand `mA : AddrExpr` with a base register or none (absolute `[disp32]`,
index-only `[x*s + disp32]`), at address size 32. Each proof is the base-register proof of the
source with three swaps: `enc_gshape32` for `enc_ashape_ix32`, `operand_any32` for `opAt_p4
(operand_ix …)` + `krAddrIx32_eq`, `gshape_split` for `cshape_split` (`Sim/Lib/AddrAny32.lean`). A
`rip` base is in no predicate here (the base is `Option Reg64`: eip-relative has no encoding,
`memMod .W32` refuses it); an `rsp` index satisfies the predicates and is covered only vacuously
through `Encodable`; Kraken's address is `krAddrAny32`, its own `AddrExpr.interp` at `.W32`,
zero-extended.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Model.MemAlu KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.MemAlu Sail
open Sail.ConcurrencyInterfaceV1 Out Out.Functions KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Sim.AddrAny

/-! ## From `Sim/Forms/Addr32/Load.lean` -/

def MovLoad64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.mov (.reg (.low d .W64))
    (.regOrMem (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

def MovLoad32AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W32 (.mov (.reg (.low d .W32))
    (.regOrMem (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

theorem movLoad64AAny_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.mov (.reg (.low d .W64))
        (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d v },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem movLoad32AAny_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W32 (.mov (.reg (.low d .W32))
        (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W32
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d (v.zeroExtend 64) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem instrSim_movLoad64AAny : InstrSimFor Enc.enc MovLoad64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x8b]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movLoad64AAny_instrEffect] at hstep
  obtain ⟨bsm, hlm, hQ, hC⟩ := load64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hlm
  rw [← hlen] at hcw hmb hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := mov67_load64_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hmod3 (hea M (by simp; omega)) (fun j hj => hcw j (by omega)) _
    (fun j hj => hmb j hj)
  rw [hreg, hri.1, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_movLoad32AAny : InstrSimFor Enc.enc MovLoad32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x8b]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movLoad32AAny_instrEffect] at hstep
  obtain ⟨bsm, hlm, hQ, hC⟩ := load32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hlm
  rw [← hlen] at hcw hmb hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := mov67_load32_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj)
  rw [hreg, hri.1, rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-! ## From `Sim/Forms/Addr32/Store.lean` -/

def MovStore64AAny (i : Instr) : Prop :=
  ∃ r bo ix e, i = .regular .W32 .W64 (.mov (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)
    (.regOrMem (.reg (.low r .W64))))

theorem movStore64AAny_instrEffect [Host] (k : Nat) (r : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.mov (.mem mA)
        (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    (dat.store (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W64) (dat.regs.get64 r) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low64]; exact Iff.rfl

theorem instrSim_movStore64AAny : InstrSimFor Enc.enc MovStore64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x89]) (Enc.regNum r) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore64AAny_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov67_store64_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg hW hmod3 (hea M (by simp; omega)) (fun j hj => hcw j (by omega))
    (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 8) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovStore32AAny (i : Instr) : Prop :=
  ∃ r bo ix e, i = .regular .W32 .W32 (.mov (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)
    (.regOrMem (.reg (.low r .W32))))

theorem movStore32AAny_instrEffect [Host] (k : Nat) (r : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W32 (.mov (.mem mA)
        (.regOrMem (.reg (.low r .W32))))) dat).All P ↔
    (dat.store (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W32) ((dat.regs.get64 r).setWidth 32) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low32]; exact Iff.rfl

theorem instrSim_movStore32AAny : InstrSimFor Enc.enc MovStore32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x89]) (Enc.regNum r) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore32AAny_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store32_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov67_store32_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 4) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovStore16AAny (i : Instr) : Prop :=
  ∃ r bo ix e, i = .regular .W32 .W16 (.mov (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)
    (.regOrMem (.reg (.low r .W16))))

theorem movStore16AAny_instrEffect [Host] (k : Nat) (r : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W16 (.mov (.mem mA)
        (.regOrMem (.reg (.low r .W16))))) dat).All P ↔
    (dat.store (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W16) ((dat.regs.get64 r).setWidth 16) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low16]; exact Iff.rfl

theorem instrSim_movStore16AAny : InstrSimFor Enc.enc MovStore16AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [0x66] ++ rx ++ [0x89]) (Enc.regNum r) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore16AAny_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store16_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ :=
    decode_one32 hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov67_store16_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 2) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

def MovStore8AAny (i : Instr) : Prop :=
  ∃ r bo ix e, i = .regular .W32 .W8 (.mov (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)
    (.regOrMem (.reg (.low r .W8))))

theorem movStore8AAny_instrEffect [Host] (k : Nat) (r : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W8 (.mov (.mem mA)
        (.regOrMem (.reg (.low r .W8))))) dat).All P ↔
    (dat.store (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W8) ((dat.regs.get64 r).setWidth 8) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← AluImm.get_low8]; exact Iff.rfl

theorem instrSim_movStore8AAny : InstrSimFor Enc.enc MovStore8AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x88]) (Enc.regNum r) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  rw [movStore8AAny_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store8_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) r hRb
  have hrun := mov67_store8_exec_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hseg hmod3 (hea M (by simp; omega))
    (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
        exact this)
    (by rw [hreg, hri.2]; exact low8_ok r hRb hnd) (by rw [hreg, hri.1]; exact hR.regs.1 r)
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_storeN_rip (n := 1) (by decide) hR he hwin hrun' hQ rfl rfl rfl rfl rfl
    (by simp [hlen, ← hpc]) hC.1

/-! ## From `Sim/Forms/Addr32/Lea.lean` -/

def Lea64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.lea (.low d .W64) ⟨Option.map RegOrRip.reg bo, ix, e⟩)

def Lea32AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W32 (.lea (.low d .W32) ⟨Option.map RegOrRip.reg bo, ix, e⟩)

theorem lea64AAny_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.lea (.low d .W64) mA)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

theorem lea32AAny_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W32 (.lea (.low d .W32) mA)) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 d (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  exact Iff.rfl

theorem instrSim_lea64AAny : InstrSimFor Enc.enc Lea64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x8d]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [lea64AAny_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, -, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := lea67_64_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr hW hmod3 (hea M (by simp; omega))
  rw [hreg, hri.1] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_lea32AAny : InstrSimFor Enc.enc Lea32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x8d]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [lea32AAny_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨md, sN, n, sb, hmd, hn, hmb, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, -, hopr, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmb hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hrun := lea67_32_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    hlck hadr (by simpa using hopr) hW hmod3 (hea M (by simp; omega))
  rw [hreg, hri.1, krAddrAny32_setWidth] at hrun
  have hrun' := hfde.trans hrun
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-! ## From `Sim/Forms/Addr32/Xor.lean` -/

def XorRM64AAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W64 (.xor (.reg (.low d .W64))
    (.regOrMem (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)))

def XorMR64AAny (i : Instr) : Prop :=
  ∃ r bo ix e, i = .regular .W32 .W64 (.xor (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)
    (.regOrMem (.reg (.low r .W64))))

theorem xorRM64AAny_instrEffect [Host] (k : Nat) (d : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.xor (.reg (.low d .W64))
        (.regOrMem (.mem mA)))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => undefined fun af : Bool =>
        .done ⟨{ d' with
            status := .from_result (dat.regs.get (.low d .W64) ^^^ v)
              { cf := false, of := false, af }
            regs := d'.regs.set (.low d .W64) (dat.regs.get (.low d .W64) ^^^ v) },
          Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem xorMR64AAny_instrEffect [Host] (k : Nat) (r : Reg64) (mA : AddrExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W32 .W64 (.xor (.mem mA)
        (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W64
      (fun a d' => undefined fun af : Bool =>
        ({ d' with
            status := .from_result (a ^^^ d'.regs.get (.low r .W64))
              { cf := false, of := false, af } }.store
          (krAddrAny32 d'.regs mA
            ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)
          (w := .W64) (a ^^^ d'.regs.get (.low r .W64))
          (fun d'' =>
            .done ⟨d'', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem instrSim_xorRM64AAny : InstrSimFor Enc.enc XorRM64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x33]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorRM64AAny_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  rw [← hlen] at hcw hmb
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hri := regIdx_bit (k := 2#2) d hRb
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  generalize BitVec.ofInt 64 (Int.ofBytes bs8) = B at hv hstep
  have hA := hR.regs.1 d
  generalize s.data.regs.get64 d = A at hstep hA
  have hspec : ∀ σ', (gpr_arith_logic_spec 8 5 A
      (rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8) f).run σ' =
      .ok (A ^^^ B, logicFlags (A ^^^ B) f, afMask) σ' := fun σ' => by
    rw [hv]; simp only [gpr_arith_logic_spec, gpr_arith_logic_spec_8, gpr_xor_spec_8_run]
  have hrun := alu67_ge_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 5 (dispatch_33_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hA) hspec
  have hpre : (x86_fetch_decode_execute ()).run σ =
      (do write_user_rflags (logicFlags (A ^^^ B) f) afMask
          write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
        { σ with regs := gprSet σ.regs d (A ^^^ B) } := by
    rw [hfde.trans hrun, hreg, hri.1, hl']
    rfl
  exact logic_gpr_finish hR d hf (hcan _ (Nat.le_refl _)) hpre _ hstep (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [hlen, ← hpc])

theorem instrSim_xorMR64AAny : InstrSimFor Enc.enc XorMR64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x31]) (Enc.regNum r) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [xorMR64AAny_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  rw [get_low64] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  have hwin := mem_of_loadBytesN hl8
  rw [← hlen] at hcw hmb hwin hstep
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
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
  have hrun := alu67_eg_mem_run hm hrip (by omega) hn (fun j hj => hcan j (by omega)) hadr hseg
    hW hmod3 (by decide) 5 rfl rfl (dispatch_31_lck hlck · · _ _ _) (hea M (by simp; omega))
    (fun j hj => hcw j (by omega)) _ (fun j hj => hmb j hj) hf
    (by rw [hreg, hri.1]; exact hB) hspec
  generalize hadE : @krAddrAny32 _ s.data.regs mA _ = ad at hrun
  have hadE' : krAddrAny32 s.data.regs mA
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

/-! ## From `Sim/Forms/Addr32/Movzx.lean` -/

def Movzx8MAAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W32 (.movzx (.reg (.low d .W32))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W8))

theorem movzx8MAAny_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W32 (.movzx (.reg (.low d .W32))
        (.mem mA : RegOrMem .W8))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W8
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.zeroExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movzx8MAAny : InstrSimFor Enc.enc Movzx8MAAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xb6]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzx8MAAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load8_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xb6) hrx ⟨t, by simp [ht]⟩ hbytes sN
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hm0 := hmb 0 (by decide)
  simp only [BitVec.add_zero] at hm0
  have hrun := movzx67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW 0xB6#8 1 rfl
    (fun seg hs => operand_mem67_run hm 1 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size1_run hm hrip
        (by have := hcw 0 (by decide); simp only [BitVec.add_zero] at this
            exact this)
        (fun j => (bs1[j]?.getD 0).toBitVec) hm0 seg hs _ _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_val (m := 8 * 1) (by decide),
    rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

def Movzx16MAAny (i : Instr) : Prop :=
  ∃ d bo ix e, i = .regular .W32 .W32 (.movzx (.reg (.low d .W32))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩ : RegOrMem .W16))

theorem movzx16MAAny_instrEffect [Host] (k : Nat) (d : Reg64) (dat : MachineData)
    (P : MachineState → Prop) (mA : AddrExpr) :
    (instrEffect k (.regular .W32 .W32 (.movzx (.reg (.low d .W32))
        (.mem mA : RegOrMem .W16))) dat).All P ↔
    (dat.load (krAddrAny32 dat.regs mA
        ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) .W16
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d ((v.zeroExtend 32).zeroExtend 64) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem instrSim_movzx16MAAny : InstrSimFor Enc.enc Movzx16MAAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hT, hsh⟩ := enc_gshape32 rfl hbs
  change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x0f, 0xb7]) (Enc.regNum d) _ T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [movzx16MAAny_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load16_all hstep
  rw [← hlen] at hl1 hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 4 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨pn, hfde⟩ := decode_two32 hm hrip (op := 0xb7) hrx ⟨t, by simp [ht]⟩ hbytes sN
    (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (fun pn => by revert pn; decide) (by decide)
    (by simpa using hmbm) (by simpa using hsib) M (by simp; omega)
  have hrun := movzx67_exec_run hm M n hn (by omega) (fun j hj => hcan j (by omega))
    (pfA_adr 0x0F#8 pn) (pfA_seg 0x0F#8 pn) (pfA_opr 0x0F#8 pn) hW 0xB7#8 2 rfl
    (fun seg hs => operand_mem67_run hm 2 seg true _ hmod3 (hea M (by simp; omega))
      (rme_size2_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _))
  rw [hreg, (regIdx_bit (k := 2#2) d hRb).1, movzx_val (m := 8 * 2) (by decide),
    rbAccN_ofBytes] at hrun
  have hrun' := hfde.trans ((dispatch_movzx67 _ (by decide) σ).trans hrun)
  rw [← hl'] at hrun'
  exact sim_gpr_rip hR d hrun' hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AddrAny
