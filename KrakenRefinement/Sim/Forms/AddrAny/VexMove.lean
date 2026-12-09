import KrakenRefinement.Sim.Forms.AddrAny.EncX
import KrakenRefinement.Sim.Forms.AddrAny.SseMove

/-!
# Stage S7: `vmovups`/`vmovdqu` with any address-size-64 memory operand

`VexMovLoadAny` (xmm and ymm loads) and `VexMovStoreAny` (xmm stores): `VexMovLoad`,
`VexMovStore` (`Sim/Forms/Vex/MoveMem.lean`) with `[b + ix + e]` replaced by any
`mA : AddrExpr`. The proofs are E15's with `enc_vexMemAny`, `operand_any` and `gshape_split`:
the VEX prefix carries X̄ (the index's high bit) and B̄ (0 without a base register), which
`rex_bits`/`DecOf` turn into the model's REX bits as before. The ymm stores stay out (I-7).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Vex

namespace KrakenRefinement.Sim.AddrAny

/-- `vmovups` or `vmovdqu` from any memory operand to an xmm or ymm register. -/
def VexMovLoadAny (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovups (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.vmovdqu (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W256 (.vmovups (.avx (.ymm a)) (.mem mA)) ∨
    i = .avx .W64 .W256 (.vmovdqu (.avx (.ymm a)) (.mem mA))

/-- `vmovups` or `vmovdqu` from an xmm register to any memory operand. Not the ymm stores
(I-7). -/
def VexMovStoreAny (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovups (.mem mA) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.vmovdqu (.mem mA) (.avx (.xmm a)))

/-! ## Encoding -/

theorem enc_vexLoadMemAny {L : Labels} {ad : Int64} {pp : Nat} {ld st : UInt8} {w : AvxWidth}
    {l : Bool} (hl : Enc.vexL w = some l) (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    {h : Enc.HintX} {a : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.vexMove pp ld st .W64 h (.avx (ctor a)) (.mem mA) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ GShape L ad (Enc.vexPrefix h.2.vex3 (decide (8 ≤ Enc.mmNum a))
      (ixX mA.idx) (baseB mA) 1 false 0 l pp ++ [ld]) (Enc.mmNum a) mA [] bs := by
  simp only [Enc.vexMove, hl, Option.bind_eq_bind, Option.bind_some] at he
  cases hv : Enc.vecNum (ctor a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := hnum a n hv
    simp only [hv, Option.bind_some] at he
    exact ⟨h16, enc_vexMemAny he⟩

theorem enc_vexStoreMemAny {L : Labels} {ad : Int64} {pp : Nat} {ld st : UInt8} {w : AvxWidth}
    {l : Bool} (hl : Enc.vexL w = some l) (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    {h : Enc.HintX} {a : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.vexMove pp ld st .W64 h (.mem mA) (.avx (ctor a)) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ GShape L ad (Enc.vexPrefix h.2.vex3 (decide (8 ≤ Enc.mmNum a))
      (ixX mA.idx) (baseB mA) 1 false 0 l pp ++ [st]) (Enc.mmNum a) mA [] bs := by
  simp only [Enc.vexMove, hl, Option.bind_eq_bind, Option.bind_some] at he
  cases hv : Enc.vecNum (ctor a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := hnum a n hv
    simp only [hv, Option.bind_some] at he
    exact ⟨h16, enc_vexMemAny he⟩

/-! ## Kraken's effects -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (dat : MachineData)

/-- Kraken's VEX.128 load of `xmm a` from `mA`: bits 128-511 cleared. -/
abbrev vloadEffXAny : Effects :=
  dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) .W128
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false

/-- Kraken's VEX.256 load of `ymm a` from `mA`: bits 256-511 cleared. -/
abbrev vloadEffYAny : Effects :=
  dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) .W256
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false

end Kraken

section Common
variable [SailChoice]

/-- Fetch, decode, dispatch and exception check of a VEX move (`10`/`11`/`6F`/`7F`, map 1,
W = 0, vvvv = 0) with the memory operand `[b + ix + e]` and the register `reg` in ModRM.reg, up
to the handler `f` (load for `10`/`6F`, store for `11`/`7F`). -/
theorem vexMov_mem_frontAny {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 : Bool} {l : Bool}
    {pp : Nat} {opc : UInt8} {reg : Nat} {A : AddrExpr}
    {bs : List UInt8} (hop : opc = 0x10 ∧ pp = 0 ∨ opc = 0x11 ∧ pp = 0 ∨ opc = 0x6F ∧ pp = 2 ∨
      opc = 0x7F ∧ pp = 2) (hreg : reg < 16) (hok : AOk A)
    (hsh : GShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx)
      (baseB A) 1 false 0 l pp ++ [opc]) reg A [] bs) (hpa : ad.toBitVec = pc)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ M n pf vp d modrm sb, n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      d.Holds vp ∧ DecOf d (decide (8 ≤ reg)) (ixX A.idx) (baseB A) false 0 l pp ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = BitVec.ofNat 4 reg ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        ((if opc = 0x10 ∨ opc = 0x6F then x86_vmovups_vmovupd_vmovdqu_vex_a
          else x86_vmovups_vmovupd_vmovdqu_vex_b) .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp opc.toBitVec modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hpp4 : pp < 4 := by
    rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hop77 : opc.toBitVec ≠ 0x77#8 := by
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) 1 false
      0 l pp ++ [opc]).length ≤ 4 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) 1 false
      0 l pp ++ [opc]).length ≤ bs.length := by rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hdec⟩ := decode_vex_m h hrip (.inl rfl)
    (by decide : 0 < 16) hpp4 ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) hop77
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits d
  have hB : logbitp_bits 0 (bits_of_int d.rex 8) = baseB A := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int d.rex 8) = ixX A.idx := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, hregf, hl, hea⟩ :=
    operand_any h hrip hpa hsh hb hc (bits_of_int d.rex 8) hB hX hok hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  rw [ite_eq_left_of_eq_true _ _ (eq_self 1), dispatch_vmov .Mode_64bit _ _ pf 0#8 vp _ sb hd hdo.vvvv opc.toBitVec
    (BitVec.ofNat 2 pp) (by
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hdo.pp,
    run_bind, Model.Sse.chk_exc_legacy_run h _ (by decide) _ hlck] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo, hmod3, ?_,
    hea _ 0#3 rfl rfl, ?_⟩
  · rw [hregf]
    exact regIdx_vec reg hreg (by rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r,
      vbit_not_beq])
  · rw [hfde]
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

end Common

/-! ## One row: a mnemonic at one width in one direction -/

section Rows

/-- The simulation of the xmm load form of one mnemonic `mk` (pp, load opcode `ld`). -/
theorem instrSim_vexLoadRowXAny (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x10 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W128
      (mk (.avx (.xmm a)) (.mem mA))) dat).All P ↔ (vloadEffXAny k a mA dat).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W128 (mk (.avx (.xmm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexLoadMemAny rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
  rw [heff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMov_mem_frontAny hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e16 : (if vbit false = 1#1 then 32 else 16 : Nat) = 16 := by decide
  have hrun := vmov_a_mem_run (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    hmod3 hea (fun seg hs => by
      rw [hdo.l, e16]
      exact Sse.rme_size16_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs ":R" _) hz
  rw [hregi, hdo.l, lBits_bit false 128 (.inl ⟨rfl, rfl⟩), setWidth_zeroExtend_128,
    rbAccN_ofBytes, vecLoad_zmmVec σ _ a ha, hMn] at hrun
  exact sim_zmm_rip hR (hfde.trans hrun) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of the ymm load form of one mnemonic `mk` (pp, load opcode `ld`). -/
theorem instrSim_vexLoadRowYAny (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x10 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W256
      (mk (.avx (.ymm a)) (.mem mA))) dat).All P ↔ (vloadEffYAny k a mA dat).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W256 (mk (.avx (.ymm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexLoadMemAny rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
  rw [heff] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := loadAvx_all256 hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMov_mem_frontAny hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e32 : (if vbit true = 1#1 then 32 else 16 : Nat) = 32 := by decide
  have hrun := vmov_a_mem_run (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    hmod3 hea (fun seg hs => by
      rw [hdo.l, e32]
      exact rme_size32_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs ":R" _) hz
  rw [hregi, hdo.l, lBits_bit true 256 (.inr ⟨rfl, rfl⟩), BitVec.setWidth_eq,
    rbAccN_ofBytes, vecLoad_zmmVec σ _ a ha, hMn] at hrun
  exact sim_zmm_rip hR (hfde.trans hrun) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of the xmm store form of one mnemonic `mk` (pp, store opcode `st`). -/
theorem instrSim_vexStoreRowXAny (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x11 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W128
      (mk (.mem mA) (.avx (.xmm a)))) dat).All P ↔ (storeEffAny k a mA dat false).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W128 (mk (.mem mA) (.avx (.xmm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexStoreMemAny rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
  rw [heff] at hstep
  obtain ⟨-, ⟨bs1, hl1⟩, hstep⟩ := storeAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMov_mem_frontAny hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmov_b_mem_run (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    (by rw [hdo.l]; rfl) hmod3 hea (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  rw [hregi, xmmVal_zmmVec _ a ha, hMn] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store16_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans hrun) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

end Rows

/-! ## The six rows -/

theorem instrSim_vmovupsLoadXAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovups (.avx (.xmm a)) (.mem mA))) :=
  instrSim_vexLoadRowXAny .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquLoadXAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovdqu (.avx (.xmm a)) (.mem mA))) :=
  instrSim_vexLoadRowXAny .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovupsLoadYAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovups (.avx (.ymm a)) (.mem mA))) :=
  instrSim_vexLoadRowYAny .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquLoadYAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovdqu (.avx (.ymm a)) (.mem mA))) :=
  instrSim_vexLoadRowYAny .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovupsStoreXAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovups (.mem mA) (.avx (.xmm a)))) :=
  instrSim_vexStoreRowXAny .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquStoreXAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovdqu (.mem mA) (.avx (.xmm a)))) :=
  instrSim_vexStoreRowXAny .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vexMovLoadAny : InstrSimFor Enc.encX VexMovLoadAny := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsLoadXAny (instrSim_or
    instrSim_vmovdquLoadXAny (instrSim_or instrSim_vmovupsLoadYAny instrSim_vmovdquLoadYAny)))
  obtain ⟨a, mA, h | h | h | h⟩ := hi
  · exact .inl ⟨a, mA, h⟩
  · exact .inr (.inl ⟨a, mA, h⟩)
  · exact .inr (.inr (.inl ⟨a, mA, h⟩))
  · exact .inr (.inr (.inr ⟨a, mA, h⟩))

theorem instrSim_vexMovStoreAny : InstrSimFor Enc.encX VexMovStoreAny := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsStoreXAny
    instrSim_vmovdquStoreXAny)
  obtain ⟨a, mA, h | h⟩ := hi
  · exact .inl ⟨a, mA, h⟩
  · exact .inr ⟨a, mA, h⟩

end KrakenRefinement.Sim.AddrAny
