import KrakenRefinement.Sim.Lib.AddrAny32X
import KrakenRefinement.Sim.Lib.Vec67Decode
import KrakenRefinement.Sim.Forms.AddrAny.Mulx
import KrakenRefinement.Model.Forms.Addr32.Movzx

/-!
# Stage T2 (item 3): `mulx r64/r32, r, m` at address size 32

`MulxM64A32`, `MulxM32A32`: S7's `MulxM64Any`, `MulxM32Any` (`Sim/Forms/AddrAny/Mulx.lean`) at
address size 32 (`67 VEX.0F38 F6`), a base register or none. Drafted by
`test/hw/t2/tools/conv32.py` from that file: `enc_vexMemAny32`, `decode_vex_m67`,
`operand_any32`, `operand_mem67_run` and the `67` handler runs.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Unary2
open KrakenRefinement.Sim.Vex KrakenRefinement.Sim.MemSrc

open KrakenRefinement.Model.Vec67 KrakenRefinement.Model.Addr32 KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.AddrAny32X

/-- `mulx hi, lo, qword [m]` at address size 32 (no `rip` base). -/
def MulxM64A32 (i : Instr) : Prop :=
  ∃ hi lo bo ix e, i = .regular .W32 .W64 (.mulx (.low hi .W64) (.low lo .W64)
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- `mulx hi, lo, dword [m]` at address size 32 (no `rip` base). -/
def MulxM32A32 (i : Instr) : Prop :=
  ∃ hi lo bo ix e, i = .regular .W32 .W32 (.mulx (.low hi .W32) (.low lo .W32)
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩))

/-- The bytes of `mulx hi, lo, mA` at width `w` (VEX.W = `W`). -/
theorem encX_mulxMem32 {w : Width} {W : Bool} (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {hi lo : Reg64} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c
      (.regular .W32 w (.mulx (.low hi w) (.low lo w) (.mem mA))) = some bs) :
    AOk mA ∧ mA.base ≠ some .rip ∧ GShape L c.addr ([0x67] ++ Enc.vexPrefix c.hint.2.vex3
      (decide (8 ≤ Enc.regNum hi)) (ixX mA.idx) (baseB mA) 2 W (Enc.regNum lo) false 3 ++ [0xf6])
      (Enc.regNum hi)
      (dispA32 mA (@ConstExpr.interp! L mA.disp ⟨c.addr, c.addr + Int64.ofNat bs.length⟩).toInt)
      [] bs := by
  have he' := encX_mulx_raw he
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Enc.mulxForms, Enc.rmMod, Option.bind_eq_bind, Option.bind_some] at he'
    obtain ⟨hok, hnr, T, hT, hs⟩ := enc_vexMemAny32 (tl := []) he'
    obtain rfl := tail_nil hT
    exact ⟨hok, hnr, hs⟩

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (hi lo : Reg64) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem mulxM64A32_instrEffect :
    (instrEffect k (.regular .W32 .W64 (.mulx (.low hi .W64) (.low lo .W64) (.mem mA)))
      dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W64 (fun v d' => .done ⟨{ d' with
        regs := (d'.regs.set64 lo (BitVec.ofInt 64
            (v.unsigned * (d'.regs.get (.low .rdx .W64)).unsigned))).set64 hi
          (BitVec.ofInt 64 ((v.unsigned * (d'.regs.get (.low .rdx .W64)).unsigned) >>> 64)) },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem mulxM32A32_instrEffect :
    (instrEffect k (.regular .W32 .W32 (.mulx (.low hi .W32) (.low lo .W32) (.mem mA)))
      dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W32 (fun v d' => .done ⟨{ d' with
        regs := (d'.regs.set64 lo ((BitVec.ofInt 32
            (v.unsigned * (d'.regs.get (.low .rdx .W32)).unsigned)).zeroExtend 64)).set64 hi
          ((BitVec.ofInt 32 ((v.unsigned * (d'.regs.get (.low .rdx .W32)).unsigned) >>>
            32)).zeroExtend 64) },
       nextPc k⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Fetch, decode and dispatch -/

/-- Fetch, VEX decode (map `0F38`), dispatch and the TYPE-13 check of `mulx hi, lo, mA`,
up to the handler, with the operand's effective address. -/
theorem mulxMem_front32 [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 W : Bool}
    {hi lo : Reg64} {A : AddrExpr} {bs : List UInt8} (hok : AOk A)
    (hnr : A.base ≠ some .rip)
    (hsh : GShape L ad ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum lo) false 3 ++ [0xf6]) (Enc.regNum hi)
      (dispA32 A (@ConstExpr.interp! L A.disp ⟨ad, ad + Int64.ofNat bs.length⟩).toInt) [] bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ (M n : Nat) (pf : BitVec 52) (vp : BitVec 24) (d : VexDec) (modrm sb : BitVec 8),
      n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧ d.Holds vp ∧ d.w = vbit W ∧
      vex_vvvv_reg_index .Mode_64bit d.vvvv = BitVec.ofNat 4 (Enc.regNum lo) ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 =
        BitVec.ofNat 4 (Enc.regNum hi) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny32 L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_mulx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp
          0xF6#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hPl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum lo) false 3 ++ [0xf6]).length ≤ 5 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : ([0x67] ++ Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum lo) false 3 ++ [0xf6]).length ≤
        bs.length := by
    rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, -, hd, hdo, hdec⟩ := decode_vex_m67 h hrip (.inr rfl)
    (regNum_lt lo) (by decide : 3 < 4) ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega))
    (by decide)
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
  rw [ite_eq_right_of_eq_false _ _ (by decide), show (0xf6 : UInt8).toBitVec = 0xF6#8 from rfl,
    dispatch_mulx _ _ _ _ _ _ _ _ hd (by rw [hdo.l]; rfl) (by rw [hdo.pp]), run_bind,
    chk_exc_type13_run] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo.w,
    by rw [hdo.vvvv, vvvv_index _ (regNum_lt lo)], ?_, hmod3, hea _ rfl, hfde⟩
  rw [hregf]
  exact regIdx_vec _ (regNum_lt hi) (by
    rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r, vbit_not_beq])

/-! ## The two widths -/

theorem instrSim_mulxM64A32Any : InstrSimFor Enc.encX (fun i => ∃ hi lo mA,
    i = .regular .W32 .W64 (.mulx (.low hi .W64) (.low lo .W64) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨hi, lo, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnr, hsh⟩ := encX_mulxMem32 (.inl ⟨rfl, rfl⟩) hbs
  rw [mulxM64A32_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iV, iR, hmod3, hea,
    hfde⟩ := mulxMem_front32 hm hrip hok hnr hsh hbytes hcan hR.regs.1
  have hrun := hfde.trans (mulx64_exec_run67 hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd (by rw [hw]; rfl) (hR.regs.1 .rdx)
    (fun seg hs => operand_mem67_run hm 8 seg true _ hmod3 hea
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _))
  rw [iV, iR, regOfIdx_ofNat_regNum, regOfIdx_ofNat_regNum, rbAcc8_ofBytes, hMn, mulHi64_comm,
    BitVec.mul_comm] at hrun
  rw [get_low64, krMulLo64, krMulHi64] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr2_rip hR lo hi hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_mulxM32A32Any : InstrSimFor Enc.encX (fun i => ∃ hi lo mA,
    i = .regular .W32 .W32 (.mulx (.low hi .W32) (.low lo .W32) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨hi, lo, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnr, hsh⟩ := encX_mulxMem32 (.inr ⟨rfl, rfl⟩) hbs
  rw [mulxM32A32_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iV, iR, hmod3, hea,
    hfde⟩ := mulxMem_front32 hm hrip hok hnr hsh hbytes hcan hR.regs.1
  have hrun := hfde.trans (mulx32_exec_run67 hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd (by rw [hw]; rfl) (hR.regs.1 .rdx)
    (fun seg hs => operand_mem67_run hm 4 seg true _ hmod3 hea
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _))
  rw [iV, iR, regOfIdx_ofNat_regNum, regOfIdx_ofNat_regNum, sw32_zx64, rbAccN_ofBytes, hMn,
    mulHi32_comm, BitVec.mul_comm] at hrun
  rw [get_low32, krMulLo32, krMulHi32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr2_rip hR lo hi hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_mulxM64A32 : InstrSimFor Enc.encX MulxM64A32 :=
  instrSim_mono (fun _ ⟨hi, lo, _, _, _, h⟩ => ⟨hi, lo, _, h⟩) instrSim_mulxM64A32Any

theorem instrSim_mulxM32A32 : InstrSimFor Enc.encX MulxM32A32 :=
  instrSim_mono (fun _ ⟨hi, lo, _, _, _, h⟩ => ⟨hi, lo, _, h⟩) instrSim_mulxM32A32Any

end KrakenRefinement.Sim.AddrAny32X
