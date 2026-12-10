import KrakenRefinement.Sim.Lib.AddrAny32X
import KrakenRefinement.Sim.Lib.Vec67Decode
import KrakenRefinement.Sim.Forms.VexA.Move

/-!
# Stage T2 (item 3): `vmovups`/`vmovdqu`/`vmovaps`/`vmovdqa` at address size 32

The VEX memory moves of S7 (`VexMovLoadAny`, `VexMovStoreAny`, `Sim/Forms/AddrAny/VexMove.lean`)
and of this stage (`VexMovALoadAny`, `VexMovAStoreAny`, `Sim/Forms/VexA/Move.lean`) at address
size 32 (`Instr.avx .W32 …`, encoded `67 VEX …`), with a base register or no base (`rip` has no
encoding at address size 32) and any index: xmm and ymm loads, xmm stores. The ymm stores stay out
(I-7).

The proofs are the address-size-64 ones with the address-size-32 bridge: `enc_vexMemAny32` for
`enc_vexMemAny` (the bytes start with `67`, the operand's displacement is its address-size-32
literal, `dispA32`), `decode_vex_m67` for `decode_vex_m` (the prefix vector has `adr = 67`),
`operand_any32` for `operand_any` (the model's effective address at `p4 = true` is Kraken's
`krAddrAny32`) and the handler runs of `Model/Lib/Vec67Vex.lean`. Kraken's alignment check
(`vmovaps`/`vmovdqa`) only removes steps, as at address size 64.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Vec67
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Vex
open KrakenRefinement.Sim.AddrAny KrakenRefinement.Sim.VexA

namespace KrakenRefinement.Sim.AddrAny32X

/-! ## The forms -/

/-- `vmovups` or `vmovdqu` from a memory operand at address size 32 (no `rip` base) to an xmm or
ymm register. -/
def VexMovLoad32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W128 (.vmovups (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W128 (.vmovdqu (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W256 (.vmovups (.avx (.ymm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W256 (.vmovdqu (.avx (.ymm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `vmovups` or `vmovdqu` from an xmm register to a memory operand at address size 32. Not the
ymm stores (I-7). -/
def VexMovStore32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W128 (.vmovups (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.xmm a))) ∨
    i = .avx .W32 .W128 (.vmovdqu (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.xmm a)))

/-- `vmovaps` or `vmovdqa` from a memory operand at address size 32 to an xmm or ymm register. -/
def VexMovALoad32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W128 (.vmovaps (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W128 (.vmovdqa (.avx (.xmm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W256 (.vmovaps (.avx (.ymm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩)) ∨
    i = .avx .W32 .W256 (.vmovdqa (.avx (.ymm a)) (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `vmovaps` or `vmovdqa` from an xmm register to a memory operand at address size 32. Not the
ymm stores (I-7). -/
def VexMovAStore32 (i : Instr) : Prop :=
  ∃ (a : RegMm) (bo : Option Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W32 .W128 (.vmovaps (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.xmm a))) ∨
    i = .avx .W32 .W128 (.vmovdqa (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.avx (.xmm a)))

/-! ## Encoding -/

theorem enc_vexLoadMemAny32 {L : Labels} {ad : Int64} {pp : Nat} {ld st : UInt8} {w : AvxWidth}
    {l : Bool} (hl : Enc.vexL w = some l) (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    {h : Enc.HintX} {a : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.vexMove pp ld st .W32 h (.avx (ctor a)) (.mem mA) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ mA.base ≠ some .rip ∧
      GShape L ad ([0x67] ++ Enc.vexPrefix h.2.vex3 (decide (8 ≤ Enc.mmNum a))
        (ixX mA.idx) (baseB mA) 1 false 0 l pp ++ [ld]) (Enc.mmNum a)
        (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt)
        [] bs := by
  simp only [Enc.vexMove, hl, Option.bind_eq_bind, Option.bind_some] at he
  cases hv : Enc.vecNum (ctor a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := hnum a n hv
    simp only [hv, Option.bind_some] at he
    obtain ⟨hok, hnr, T, hT, hs⟩ := enc_vexMemAny32 (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, hnr, hs⟩

theorem enc_vexStoreMemAny32 {L : Labels} {ad : Int64} {pp : Nat} {ld st : UInt8} {w : AvxWidth}
    {l : Bool} (hl : Enc.vexL w = some l) (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    {h : Enc.HintX} {a : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.vexMove pp ld st .W32 h (.mem mA) (.avx (ctor a)) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ mA.base ≠ some .rip ∧
      GShape L ad ([0x67] ++ Enc.vexPrefix h.2.vex3 (decide (8 ≤ Enc.mmNum a))
        (ixX mA.idx) (baseB mA) 1 false 0 l pp ++ [st]) (Enc.mmNum a)
        (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt)
        [] bs := by
  simp only [Enc.vexMove, hl, Option.bind_eq_bind, Option.bind_some] at he
  cases hv : Enc.vecNum (ctor a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := hnum a n hv
    simp only [hv, Option.bind_some] at he
    obtain ⟨hok, hnr, T, hT, hs⟩ := enc_vexMemAny32 (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, hnr, hs⟩

/-! ## Kraken's effects -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (dat : MachineData) (ca : Bool)

/-- Kraken's VEX.128 load of `xmm a` from `mA` at address size 32: bits 128-511 cleared. -/
abbrev vloadEffX32 : Effects :=
  dat.loadAvx (krAddrAny32 dat.regs mA (rngOf k)) .W128
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false

/-- Kraken's VEX.256 load of `ymm a` from `mA` at address size 32: bits 256-511 cleared. -/
abbrev vloadEffY32 : Effects :=
  dat.loadAvx (krAddrAny32 dat.regs mA (rngOf k)) .W256
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false

/-- `vloadEffX32` with alignment check `ca`. -/
abbrev vloadEffX32C : Effects :=
  dat.loadAvx (krAddrAny32 dat.regs mA (rngOf k)) .W128
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

/-- `vloadEffY32` with alignment check `ca`. -/
abbrev vloadEffY32C : Effects :=
  dat.loadAvx (krAddrAny32 dat.regs mA (rngOf k)) .W256
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

/-- Kraken's 128-bit store of `xmm a` to `mA` at address size 32, alignment check `ca`. -/
abbrev storeEff32 : Effects :=
  dat.storeAvx (krAddrAny32 dat.regs mA (rngOf k)) (w := .W128) ((dat.zmms.get512 a).take 128)
    (fun d' => .done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

end Kraken

section Common
variable [SailChoice]

/-- Fetch, decode, dispatch and exception check of a VEX move (`10`/`11`/`6F`/`7F`, map 1,
W = 0, vvvv = 0) with the memory operand `[b + ix + e]` and the register `reg` in ModRM.reg, up
to the handler `f` (load for `10`/`6F`, store for `11`/`7F`). -/
theorem vexMov_mem_front32 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 : Bool} {l : Bool}
    {pp : Nat} {opc : UInt8} {reg : Nat} {A : AddrExpr}
    {bs : List UInt8} (hop : opc = 0x10 ∧ pp = 0 ∨ opc = 0x11 ∧ pp = 0 ∨ opc = 0x6F ∧ pp = 2 ∨
      opc = 0x7F ∧ pp = 2) (hreg : reg < 16) (hok : AOk A)
    (hnr : A.base ≠ some .rip)
    (hsh : GShape L ad ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx)
      (baseB A) 1 false 0 l pp ++ [opc]) reg
      (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) [] bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ M n pf vp d modrm sb, n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧
      d.Holds vp ∧ DecOf d (decide (8 ≤ reg)) (ixX A.idx) (baseB A) false 0 l pp ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = BitVec.ofNat 4 reg ∧
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny32 L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        ((if opc = 0x10 ∨ opc = 0x6F then x86_vmovups_vmovupd_vmovdqu_vex_a
          else x86_vmovups_vmovupd_vmovdqu_vex_b) .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp opc.toBitVec modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hpp4 : pp < 4 := by
    rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hop77 : opc.toBitVec ≠ 0x77#8 := by
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hPl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) 1 false
      0 l pp ++ [opc]).length ≤ 5 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) 1 false
      0 l pp ++ [opc]).length ≤ bs.length := by rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hdec⟩ := decode_vex_m67 h hrip (.inl rfl)
    (by decide : 0 < 16) hpp4 ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) hop77
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits d
  have hB : logbitp_bits 0 (bits_of_int d.rex 8) = baseB A := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int d.rex 8) = ixX A.idx := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, -, hregf, hl, hea⟩ :=
    operand_any32 h hrip hsh hb hc (bits_of_int d.rex 8) hB hX hok hnr hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  rw [ite_eq_left_of_eq_true _ _ (eq_self 1), dispatch_vmov .Mode_64bit _ _ pf 0#8 vp _ sb hd hdo.vvvv opc.toBitVec
    (BitVec.ofNat 2 pp) (by
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hdo.pp,
    run_bind, Model.Sse.chk_exc_legacy_run h _ (by decide) _ hlck] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo, hmod3, ?_,
    hea _ rfl, ?_⟩
  · rw [hregf]
    exact regIdx_vec reg hreg (by rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r,
      vbit_not_beq])
  · rw [hfde]
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

end Common

section Rows

/-- The simulation of the xmm load form of one mnemonic `mk` (pp, load opcode `ld`). -/
theorem instrSim_vexLoadRowX32 (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x10 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W128
      (mk (.avx (.xmm a)) (.mem mA))) dat).All P ↔ (vloadEffX32 k a mA dat).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W128 (mk (.avx (.xmm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, hsh⟩ := enc_vexLoadMemAny32 rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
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
    hfde⟩ := vexMov_mem_front32 hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hnr hsh hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e16 : (if vbit false = 1#1 then 32 else 16 : Nat) = 16 := by decide
  have hrun := vmov_a_mem_run67 (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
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
theorem instrSim_vexLoadRowY32 (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x10 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W256
      (mk (.avx (.ymm a)) (.mem mA))) dat).All P ↔ (vloadEffY32 k a mA dat).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W256 (mk (.avx (.ymm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, hsh⟩ := enc_vexLoadMemAny32 rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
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
    hfde⟩ := vexMov_mem_front32 hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hnr hsh hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e32 : (if vbit true = 1#1 then 32 else 16 : Nat) = 32 := by decide
  have hrun := vmov_a_mem_run67 (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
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
theorem instrSim_vexStoreRowX32 (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x11 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W128
      (mk (.mem mA) (.avx (.xmm a)))) dat).All P ↔ (storeEff32 k a mA dat false).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W128 (mk (.mem mA) (.avx (.xmm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, hsh⟩ := enc_vexStoreMemAny32 rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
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
    hfde⟩ := vexMov_mem_front32 hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hnr hsh hbytes hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmov_b_mem_run67 (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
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

theorem instrSim_vmovupsLoadX32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.vmovups (.avx (.xmm a)) (.mem mA))) :=
  instrSim_vexLoadRowX32 .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquLoadX32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.vmovdqu (.avx (.xmm a)) (.mem mA))) :=
  instrSim_vexLoadRowX32 .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovupsLoadY32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W256 (.vmovups (.avx (.ymm a)) (.mem mA))) :=
  instrSim_vexLoadRowY32 .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquLoadY32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W256 (.vmovdqu (.avx (.ymm a)) (.mem mA))) :=
  instrSim_vexLoadRowY32 .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovupsStoreX32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.vmovups (.mem mA) (.avx (.xmm a)))) :=
  instrSim_vexStoreRowX32 .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquStoreX32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.vmovdqu (.mem mA) (.avx (.xmm a)))) :=
  instrSim_vexStoreRowX32 .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vexMovLoad32 : InstrSimFor Enc.encX VexMovLoad32 := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsLoadX32 (instrSim_or
    instrSim_vmovdquLoadX32 (instrSim_or instrSim_vmovupsLoadY32 instrSim_vmovdquLoadY32)))
  obtain ⟨a, bo, ix, e, h | h | h | h⟩ := hi
  · exact .inl ⟨a, _, h⟩
  · exact .inr (.inl ⟨a, _, h⟩)
  · exact .inr (.inr (.inl ⟨a, _, h⟩))
  · exact .inr (.inr (.inr ⟨a, _, h⟩))

theorem instrSim_vexMovStore32 : InstrSimFor Enc.encX VexMovStore32 := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsStoreX32
    instrSim_vmovdquStoreX32)
  obtain ⟨a, bo, ix, e, h | h⟩ := hi
  · exact .inl ⟨a, _, h⟩
  · exact .inr ⟨a, _, h⟩


section Common
variable [SailChoice]

/-- Fetch, decode, dispatch and exception check of an aligned VEX move (`28`/`29` with pp = 0,
`6F`/`7F` with pp = 1; map 1, W = 0, vvvv = 0) with the memory operand `A` and the register `reg`
in ModRM.reg, up to the handler (load for `28`/`6F`, store for `29`/`7F`). -/
theorem vexMovA_mem_front32 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 : Bool} {l : Bool}
    {pp : Nat} {opc : UInt8} {reg : Nat} {A : AddrExpr}
    {bs : List UInt8} (hop : opc = 0x28 ∧ pp = 0 ∨ opc = 0x29 ∧ pp = 0 ∨ opc = 0x6F ∧ pp = 1 ∨
      opc = 0x7F ∧ pp = 1) (hreg : reg < 16) (hok : AOk A)
    (hnr : A.base ≠ some .rip)
    (hsh : GShape L ad ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx)
      (baseB A) 1 false 0 l pp ++ [opc]) reg
      (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) [] bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ M n pf vp d modrm sb, n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧
      d.Holds vp ∧ DecOf d (decide (8 ≤ reg)) (ixX A.idx) (baseB A) false 0 l pp ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = BitVec.ofNat 4 reg ∧
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny32 L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        ((if opc = 0x28 ∨ opc = 0x6F then x86_vmovaps_vmovapd_vmovdqa_vex_a
          else x86_vmovaps_vmovapd_vmovdqa_vex_b) .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp opc.toBitVec modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hpp4 : pp < 4 := by
    rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hop77 : opc.toBitVec ≠ 0x77#8 := by
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hPl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) 1 false
      0 l pp ++ [opc]).length ≤ 5 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) 1 false
      0 l pp ++ [opc]).length ≤ bs.length := by rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hdec⟩ := decode_vex_m67 h hrip (.inl rfl)
    (by decide : 0 < 16) hpp4 ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) hop77
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits d
  have hB : logbitp_bits 0 (bits_of_int d.rex 8) = baseB A := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int d.rex 8) = ixX A.idx := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, -, hregf, hl, hea⟩ :=
    operand_any32 h hrip hsh hb hc (bits_of_int d.rex 8) hB hX hok hnr hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  rw [ite_eq_left_of_eq_true _ _ (eq_self 1), dispatch_vmova .Mode_64bit _ _ pf 0#8 vp _ sb hd hdo.vvvv opc.toBitVec
    (BitVec.ofNat 2 pp) (by
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hdo.pp,
    run_bind, Model.Sse.chk_exc_legacy_run h _ (by decide) _ hlck] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo, hmod3, ?_,
    hea _ rfl, ?_⟩
  · rw [hregf]
    exact regIdx_vec reg hreg (by rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r,
      vbit_not_beq])
  · rw [hfde]
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp



end Common

section Rows

/-- The simulation of the xmm load form of one mnemonic `mk` (pp, load opcode `ld`). -/
theorem instrSim_vexALoadRowX32 (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x28 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 1)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W128
      (mk (.avx (.xmm a)) (.mem mA))) dat).All P ↔ (vloadEffX32C k a mA dat true).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W128 (mk (.avx (.xmm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, hsh⟩ := enc_vexLoadMemAny32 rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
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
    hfde⟩ := vexMovA_mem_front32 hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hnr hsh hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e16 : (if vbit false = 1#1 then 32 else 16 : Nat) = 16 := by decide
  have hrun := vmova_a_mem_run67 (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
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
theorem instrSim_vexALoadRowY32 (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x28 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 1)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W256
      (mk (.avx (.ymm a)) (.mem mA))) dat).All P ↔ (vloadEffY32C k a mA dat true).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W256 (mk (.avx (.ymm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, hsh⟩ := enc_vexLoadMemAny32 rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
  rw [heff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all256C hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMovA_mem_front32 hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hnr hsh hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e32 : (if vbit true = 1#1 then 32 else 16 : Nat) = 32 := by decide
  have hrun := vmova_a_mem_run67 (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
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
theorem instrSim_vexAStoreRowX32 (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x29 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 1)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W32 .W128
      (mk (.mem mA) (.avx (.xmm a)))) dat).All P ↔ (storeEff32 k a mA dat true).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W32 .W128 (mk (.mem mA) (.avx (.xmm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hnr, hsh⟩ := enc_vexStoreMemAny32 rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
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
    hfde⟩ := vexMovA_mem_front32 hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hnr hsh hbytes hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmova_b_mem_run67 (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    (by rw [hdo.l]; rfl) hmod3 hea (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  rw [hregi, xmmVal_zmmVec _ a ha, hMn] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store16_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans hrun) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

end Rows

theorem instrSim_vmovapsLoadX32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.vmovaps (.avx (.xmm a)) (.mem mA))) :=
  instrSim_vexALoadRowX32 .vmovaps 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaLoadX32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.vmovdqa (.avx (.xmm a)) (.mem mA))) :=
  instrSim_vexALoadRowX32 .vmovdqa 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovapsLoadY32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W256 (.vmovaps (.avx (.ymm a)) (.mem mA))) :=
  instrSim_vexALoadRowY32 .vmovaps 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaLoadY32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W256 (.vmovdqa (.avx (.ymm a)) (.mem mA))) :=
  instrSim_vexALoadRowY32 .vmovdqa 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovapsStoreX32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.vmovaps (.mem mA) (.avx (.xmm a)))) :=
  instrSim_vexAStoreRowX32 .vmovaps 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaStoreX32 : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W32 .W128 (.vmovdqa (.mem mA) (.avx (.xmm a)))) :=
  instrSim_vexAStoreRowX32 .vmovdqa 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

/-- The aligned VEX loads at any address-size-64 operand. -/
theorem instrSim_vexMovALoad32 : InstrSimFor Enc.encX VexMovALoad32 := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovapsLoadX32 (instrSim_or
    instrSim_vmovdqaLoadX32 (instrSim_or instrSim_vmovapsLoadY32 instrSim_vmovdqaLoadY32)))
  obtain ⟨a, bo, ix, e, h | h | h | h⟩ := hi
  · exact .inl ⟨a, _, h⟩
  · exact .inr (.inl ⟨a, _, h⟩)
  · exact .inr (.inr (.inl ⟨a, _, h⟩))
  · exact .inr (.inr (.inr ⟨a, _, h⟩))

/-- The aligned VEX xmm stores at any address-size-64 operand. -/
theorem instrSim_vexMovAStore32 : InstrSimFor Enc.encX VexMovAStore32 := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovapsStoreX32
    instrSim_vmovdqaStoreX32)
  obtain ⟨a, bo, ix, e, h | h⟩ := hi
  · exact .inl ⟨a, _, h⟩
  · exact .inr ⟨a, _, h⟩


end KrakenRefinement.Sim.AddrAny32X
