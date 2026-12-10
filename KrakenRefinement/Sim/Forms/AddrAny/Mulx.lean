import KrakenRefinement.Sim.Forms.AddrAny.EncX

/-!
# Stage S7: `mulx r64/r32, r, m` with any address-size-64 memory operand

`MulxM64Any`, `MulxM32Any`: S5's `MulxM64`, `MulxM32` (`Sim/Forms/MemSrc/Mulx.lean`) with
`[b + ix + e]` replaced by any `mA : AddrExpr`, by S5's scripts with `enc_vexMemAny`,
`operand_any`, `gshape_split` (map `0F38`, so always the three-byte VEX prefix).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Unary2
open KrakenRefinement.Sim.Vex KrakenRefinement.Sim.MemSrc

namespace KrakenRefinement.Sim.AddrAny

/-- `mulx hi, lo, qword mA` (any address-size-64 operand). -/
def MulxM64Any (i : Instr) : Prop :=
  ∃ hi lo mA, i = .regular .W64 .W64 (.mulx (.low hi .W64) (.low lo .W64) (.mem mA))

/-- `mulx hi, lo, dword mA` (any address-size-64 operand). -/
def MulxM32Any (i : Instr) : Prop :=
  ∃ hi lo mA, i = .regular .W64 .W32 (.mulx (.low hi .W32) (.low lo .W32) (.mem mA))

/-- The bytes of `mulx hi, lo, mA` at width `w` (VEX.W = `W`). -/
theorem encX_mulxMemAny {w : Width} {W : Bool} (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {hi lo : Reg64} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c
      (.regular .W64 w (.mulx (.low hi w) (.low lo w) (.mem mA))) = some bs) :
    AOk mA ∧ GShape L c.addr (Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.regNum hi))
      (ixX mA.idx) (baseB mA) 2 W (Enc.regNum lo) false 3 ++ [0xf6]) (Enc.regNum hi) mA [] bs := by
  have he' := encX_mulx_raw he
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Enc.mulxForms, Enc.rmMod, Option.bind_eq_bind, Option.bind_some] at he'
    exact enc_vexMemAny he'

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (hi lo : Reg64) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem mulxM64Any_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.mulx (.low hi .W64) (.low lo .W64) (.mem mA)))
      dat).All P ↔
    (dat.load (addrMA k mA dat) .W64 (fun v d' => .done ⟨{ d' with
        regs := (d'.regs.set64 lo (BitVec.ofInt 64
            (v.unsigned * (d'.regs.get (.low .rdx .W64)).unsigned))).set64 hi
          (BitVec.ofInt 64 ((v.unsigned * (d'.regs.get (.low .rdx .W64)).unsigned) >>> 64)) },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem mulxM32Any_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.mulx (.low hi .W32) (.low lo .W32) (.mem mA)))
      dat).All P ↔
    (dat.load (addrMA k mA dat) .W32 (fun v d' => .done ⟨{ d' with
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
theorem mulxMem_frontAny [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 W : Bool}
    {hi lo : Reg64} {A : AddrExpr} {bs : List UInt8} (hok : AOk A)
    (hsh : GShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum lo) false 3 ++ [0xf6]) (Enc.regNum hi) A [] bs)
    (hpa : ad.toBitVec = pc)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ (M n : Nat) (pf : BitVec 52) (vp : BitVec 24) (d : VexDec) (modrm sb : BitVec 8),
      n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ d.Holds vp ∧ d.w = vbit W ∧
      vex_vvvv_reg_index .Mode_64bit d.vvvv = BitVec.ofNat 4 (Enc.regNum lo) ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 =
        BitVec.ofNat 4 (Enc.regNum hi) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_mulx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp
          0xF6#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum lo) false 3 ++ [0xf6]).length ≤ 4 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX A.idx)
      (baseB A) 2 W (Enc.regNum lo) false 3 ++ [0xf6]).length ≤
        bs.length := by
    rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, -, hd, hdo, hdec⟩ := decode_vex_m h hrip (.inr rfl)
    (regNum_lt lo) (by decide : 3 < 4) ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega))
    (by decide)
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
  rw [ite_eq_right_of_eq_false _ _ (by decide), show (0xf6 : UInt8).toBitVec = 0xF6#8 from rfl,
    dispatch_mulx _ _ _ _ _ _ _ _ hd (by rw [hdo.l]; rfl) (by rw [hdo.pp]), run_bind,
    chk_exc_type13_run] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo.w,
    by rw [hdo.vvvv, vvvv_index _ (regNum_lt lo)], ?_, hmod3, hea _ 0#3 rfl rfl, hfde⟩
  rw [hregf]
  exact regIdx_vec _ (regNum_lt hi) (by
    rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r, vbit_not_beq])

/-! ## The two widths -/

theorem instrSim_mulxM64Any : InstrSimFor Enc.encX MulxM64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨hi, lo, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_mulxMemAny (.inl ⟨rfl, rfl⟩) hbs
  rw [mulxM64Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iV, iR, hmod3, hea,
    hfde⟩ := mulxMem_frontAny hm hrip hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  have hrun := hfde.trans (mulx64_exec_run hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd (by rw [hw]; rfl) (hR.regs.1 .rdx)
    (fun seg hs => operand_mem_run hm 8 seg true _ hmod3 hea
      (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _))
  rw [iV, iR, regOfIdx_ofNat_regNum, regOfIdx_ofNat_regNum, rbAcc8_ofBytes, hMn, mulHi64_comm,
    BitVec.mul_comm] at hrun
  rw [get_low64, krMulLo64, krMulHi64] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr2_rip hR lo hi hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_mulxM32Any : InstrSimFor Enc.encX MulxM32Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨hi, lo, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_mulxMemAny (.inr ⟨rfl, rfl⟩) hbs
  rw [mulxM32Any_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iV, iR, hmod3, hea,
    hfde⟩ := mulxMem_frontAny hm hrip hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  have hrun := hfde.trans (mulx32_exec_run hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd (by rw [hw]; rfl) (hR.regs.1 .rdx)
    (fun seg hs => operand_mem_run hm 4 seg true _ hmod3 hea
      (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _))
  rw [iV, iR, regOfIdx_ofNat_regNum, regOfIdx_ofNat_regNum, sw32_zx64, rbAccN_ofBytes, hMn,
    mulHi32_comm, BitVec.mul_comm] at hrun
  rw [get_low32, krMulLo32, krMulHi32] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr2_rip hR lo hi hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.AddrAny
