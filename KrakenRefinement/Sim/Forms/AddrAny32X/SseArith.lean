import KrakenRefinement.Sim.Forms.AddrAny.SseArith
import KrakenRefinement.Sim.Forms.AddrAny32X.SseMove
import KrakenRefinement.Model.Forms.MemSrc.ImulRmi
import KrakenRefinement.Sim.Forms.Sse.ArithMem
import KrakenRefinement.Model.Lib.AddrAnySse

/-!
# Stage T2 (item 3): `paddd`/`pshufd xmm, m128` at address size 32

`SsePadddMA32`, `SsePshufdMA32`: S7's `SsePadddMAny`, `SsePshufdMAny`
(`Sim/Forms/AddrAny/SseArith.lean`) at address size 32 (`67 66 [REX] 0F op`), a base register or
none, with `enc_sseMemAny32`, `operand_any32`, `decode_sse_m67` and the `67` twins of the
handlers (`Model/Lib/Sse67.lean`). With no rip-relative operand at address size 32, `pshufd`'s
immediate does not move the effective address (`effective_addr_nib`). Kraken checks alignment
(`gp_unaligned`, `False`, at an unaligned address).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.AddrAny
open KrakenRefinement.Model.Sse67 KrakenRefinement.Sim.Sse67 KrakenRefinement.Model.MemSrc

namespace KrakenRefinement.Sim.AddrAny32X

/-- `paddd` into an xmm register from memory at address size 32 (no `rip` base). -/
def SsePadddMA32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W128 (.paddd (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `pshufd` into an xmm register from memory at address size 32 (no `rip` base). -/
def SsePshufdMA32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e c : ConstExpr),
    i = .avx .W32 .W128 (.pshufd (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) c)

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (c : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem padddMA32_eff : (instrEffect k (.avx .W32 .W128
    (.paddd (.avx (.xmm a)) (.mem mA))) dat).All P ↔
    (dat.loadAvx (krAddrAny32 dat.regs mA (rngOf k)) .W128
      (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a ((d'.zmms.get512 a).replaceLow
        (BitVec.packedBinOp 32 (· + ·) ((d'.zmms.get512 a).take 128) v)) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) true).All P :=
  Iff.rfl

theorem pshufdMA32_eff : (instrEffect k (.avx .W32 .W128
    (.pshufd (.avx (.xmm a)) (.mem mA) c)) dat).All P ↔
    (dat.loadAvx (krAddrAny32 dat.regs mA (rngOf k)) .W128
      (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a ((d'.zmms.get512 a).replaceLow
        (v.shuffleDwords (immByte k c))) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) true).All P :=
  Iff.rfl

end Kraken

theorem enc_padddMA32 {L : Labels} {ad : Int64} {h : Enc.HintX} {a : RegMm} {mA : AddrExpr}
    {bs : List UInt8}
    (he : Enc.avxForms .W32 h (AvxOperation.paddd (w := .W128) (.avx (.xmm a)) (.mem mA)) >>=
      Enc.firstFit L ad = some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ mA.base ≠ some .rip ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx) (baseB mA) false false = some rx ∧
      GShape L ad ([0x67] ++ [0x66] ++ rx ++ [0x0f, 0xfe]) (Enc.mmNum a)
        (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) [] bs := by
  simp only [Enc.avxForms, Enc.vecRmMod] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, hnr, rx, T, hrex, hT, hsh⟩ :=
      enc_sseMemAny32 (pre := [0x66]) (opc := 0xfe) (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, hnr, rx, hrex, hsh⟩

theorem enc_pshufdMA32 {L : Labels} {ad : Int64} {h : Enc.HintX} {a : RegMm} {mA : AddrExpr}
    {c : ConstExpr} {bs : List UInt8}
    (he : Enc.avxForms .W32 h (AvxOperation.pshufd (w := .W128) (.avx (.xmm a)) (.mem mA) c) >>=
      Enc.firstFit L ad = some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ mA.base ≠ some .rip ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx) (baseB mA) false false = some rx ∧
      GShape L ad ([0x67] ++ [0x66] ++ rx ++ [0x0f, 0x70]) (Enc.mmNum a)
        (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt)
        (Enc.leBytes (Narrow.immV L ad bs c) 1) bs := by
  simp only [Enc.avxForms, Enc.vecRmMod] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, hnr, rx, T, hrex, hT, hsh⟩ :=
      enc_sseMemAny32 (pre := [0x66]) (opc := 0x70) (tl := [Enc.imm8 c]) he
    obtain ⟨rfl, -⟩ := tail_num hT
    exact ⟨h16, hok, hnr, rx, hrex, hsh⟩

theorem instrSim_padddMA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.paddd (.avx (.xmm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hok, hnr, rx, hrex, hsh⟩ := enc_padddMA32 (encX_avx hbs)
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  rw [padddMA32_eff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr5, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnr hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = ([0x67] ++ [0x66] ++ rx ++ [(0x0f : UInt8), 0xfe]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : ([0x67] ++ [0x66] ++ rx ++ [(0x0f : UInt8), 0xfe]).length = rx.length + 4 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hP] at hl hM
  simp only [List.length_nil, Nat.add_zero] at hl
  have hl' : bs.length = M + n := by omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m67 hm hrip (.inr (.inl rfl)) hrx ⟨t, ht⟩
    hbytes sN (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) 0x66#8
    (by decide) (by decide) hmbm hsib M (by rw [hP]; omega)
  have hrun := paddd_mem_run67 hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (hea M (by rw [hP]; omega)) (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  simp only [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', rbAccN_ofBytes,
    xmmSet_zmmVec σ _ a ha, zmmVec_xmm _ _ ha] at hrun
  rw [← hl'] at hrun
  exact sim_zmm_rip hR (hfde.trans ((dispatch_FE_run hm hlck _ _ _ _ _).trans hrun)) hQ rfl rfl
    rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

theorem instrSim_pshufdMA32Any : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr)
    (c : ConstExpr), i = .avx .W32 .W128 (.pshufd (.avx (.xmm a)) (.mem mA) c)) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hok, hnr, rx, hrex, hsh⟩ := enc_pshufdMA32 (encX_avx hbs)
  generalize hvv : Narrow.immV _ _ bs c = v at hsh
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  rw [pshufdMA32_eff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr5, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnr hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = ([0x67] ++ [0x66] ++ rx ++ [(0x0f : UInt8), 0x70]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : ([0x67] ++ [0x66] ++ rx ++ [(0x0f : UInt8), 0x70]).length = rx.length + 4 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hP] at hl hM
  have hT1 : (Enc.leBytes v 1).length = 1 := by simp [Enc.leBytes]
  rw [hT1] at hl
  have hl' : bs.length = M + n + 1 := by omega
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT
    rw [List.length_append, hT1] at this; omega
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n))]? =
      some (BitVec.ofInt 8 v) := by
    rw [hbytes (M + n) (by omega), ← leBytes_one]
    congr 2
    simp only [hXT]
    rw [List.getElem_append_right (by omega)]
    simp [hXl, Enc.leBytes]
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m67 hm hrip (.inr (.inl rfl)) hrx ⟨t, ht⟩
    hbytes sN (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) 0x66#8
    (by decide) (by decide) hmbm hsib M (by rw [hP]; omega)
  have hrun := pshufd_mem_run_k67 hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (by rw [effective_addr_nib _ _ _ _ _ _ 1#3 hnr5]; exact hea M (by rw [hP]; omega)) (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hib hz
  have himm : BitVec.ofInt 8 v = immByte k c := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  simp only [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', rbAccN_ofBytes,
    xmmSet_zmmVec σ _ a ha, himm] at hrun
  rw [← hl'] at hrun
  exact sim_zmm_rip hR (hfde.trans ((dispatch_70_run hm hlck _ _ _ _ _).trans hrun)) hQ rfl rfl
    rfl rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

theorem instrSim_padddMA32 : InstrSimFor Enc.encX SsePadddMA32 :=
  instrSim_mono (fun _ ⟨a, _, _, _, h⟩ => ⟨a, _, h⟩) instrSim_padddMA32Any

theorem instrSim_pshufdMA32 : InstrSimFor Enc.encX SsePshufdMA32 :=
  instrSim_mono (fun _ ⟨a, _, _, _, c, h⟩ => ⟨a, _, c, h⟩) instrSim_pshufdMA32Any

/-- `paddd` or `pshufd` with a memory source at address size 32. -/
def SseArithMA32 (i : Instr) : Prop := SsePadddMA32 i ∨ SsePshufdMA32 i

theorem instrSim_sseArithMA32 : InstrSimFor Enc.encX SseArithMA32 :=
  instrSim_or instrSim_padddMA32 instrSim_pshufdMA32

end KrakenRefinement.Sim.AddrAny32X
