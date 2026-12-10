import KrakenRefinement.Sim.Forms.Vex.Mulx
import KrakenRefinement.Sim.Forms.Vex.MoveMem
import KrakenRefinement.Sim.Forms.MemSrc.Mul
import KrakenRefinement.Model.Forms.MemSrc.Mulx

/-!
# Stage S5 (`MemSrc`): `mulx` with a memory source, at 64 and 32 bits (C-4)

`mulx hi, lo, [b + e]` or `[b + x*s + e]` (address size 64): `VEX.LZ.F2.0F38.W1 F6 /r` (64 bits)
and `.W0` (32 bits), `hi` in ModRM.reg, `lo` in VEX.vvvv, under `Enc.encX` (`mulxForms`, through
`rmMod`'s memory branch). Kraken (`Sem:739-745`) loads the source, reads `rdx` at the width,
writes the low half of the unsigned product to `lo` and then the high half to `hi`, no flag; the
model (`mulx64_exec_run`, `mulx32_exec_run`) reads the same bytes and writes the same registers
in the same order. `MulxM64`, `MulxM32` (every register triple, including `hi = lo`) and their
simulations. The batch is `S_mulxMem`, in `S_C` (`KR/Ext/SetX.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Unary2 KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Unary2
open KrakenRefinement.Sim.Vex

namespace KrakenRefinement.Sim.MemSrc

/-- `mulx hi, lo, qword [b + ix + e]`. -/
def MulxM64 (i : Instr) : Prop :=
  ∃ hi lo b ix e, i = .regular .W64 .W64 (.mulx (.low hi .W64) (.low lo .W64) (memR b ix e))

/-- `mulx hi, lo, dword [b + ix + e]`. -/
def MulxM32 (i : Instr) : Prop :=
  ∃ hi lo b ix e, i = .regular .W64 .W32 (.mulx (.low hi .W32) (.low lo .W32) (memR b ix e))

/-- The batch of `mulx` with a memory source (stage S5, group C). -/
def S_mulxMem (i : Instr) : Prop := MulxM64 i ∨ MulxM32 i

/-! ## Encoding -/

/-- The bytes of `VEX.map.W.vvvv.L.pp opc /r` with `reg` in ModRM.reg and the memory operand
`[b + ix + e]` (`enc_vexMem` at any map, W and vvvv). -/
theorem enc_vexMemG {L : Labels} {ad : Int64} {vh : Enc.VexHint} {map : Nat} {W : Bool}
    {vvvv : Nat} {l : Bool} {pp : Nat} {opc : UInt8} {reg : Nat} {ch : Enc.Choice} {b : Reg64}
    {ix : Option AddrIndex} {e : ConstExpr} {bs : List UInt8}
    (he : (Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ >>= fun m =>
      some (Enc.vexForms vh map W vvvv l pp opc reg m)) >>= Enc.firstFit L ad = some bs) :
    IxOk ix ∧ AShape L ad (Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX ix)
      (decide (8 ≤ Enc.regNum b)) map W vvvv l pp ++ [opc]) reg b ix e [] bs := by
  have key : ∀ X, Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ =
      some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
        (Enc.dispCands .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
      X = ixX ix → AShape L ad (Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX ix)
        (decide (8 ≤ Enc.regNum b)) map W vvvv l pp ++ [opc]) reg b ix e [] bs := by
    intro X hm hX
    subst hX
    rw [hm] at he
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.vexForms, List.nil_append] at he
    obtain ⟨T, hT, hc⟩ := ff_shape (tl := []) he
    obtain rfl := tail_nil hT
    unfold AShape CShape
    rcases hc with ⟨h1, h2, h3⟩ | hc | hc
    · exact Or.inl ⟨h1, h2, by simpa using h3⟩
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)
  cases ix with
  | none => exact ⟨trivial, key _ (memMod_bd _ _ _) rfl⟩
  | some ai =>
    obtain ⟨x, s⟩ := ai
    by_cases hx : x = .rsp
    · subst hx; simp [Enc.memMod] at he
    · exact ⟨hx, key _ (memMod_bi _ _ _ _ _ hx) rfl⟩

/-- The bytes of `mulx hi, lo, [b + ix + e]` at width `w` (VEX.W = `W`). -/
theorem encX_mulxMem {w : Width} {W : Bool} (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {hi lo b : Reg64} {ix : Option AddrIndex}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c
      (.regular .W64 w (.mulx (.low hi w) (.low lo w) (memR b ix e))) = some bs) :
    IxOk ix ∧ AShape L c.addr (Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.regNum hi)) (ixX ix)
      (decide (8 ≤ Enc.regNum b)) 2 W (Enc.regNum lo) false 3 ++ [0xf6]) (Enc.regNum hi) b ix e
      [] bs := by
  have he' := encX_mulx_raw he
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Enc.mulxForms, Enc.rmMod, Option.bind_eq_bind, Option.bind_some] at he'
    exact enc_vexMemG he'

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (hi lo b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem mulxM64_instrEffect :
    (instrEffect k (.regular .W64 .W64 (.mulx (.low hi .W64) (.low lo .W64) (memR b ix e)))
      dat).All P ↔
    (dat.load (addrM k b ix e dat) .W64 (fun v d' => .done ⟨{ d' with
        regs := (d'.regs.set64 lo (BitVec.ofInt 64
            (v.unsigned * (d'.regs.get (.low .rdx .W64)).unsigned))).set64 hi
          (BitVec.ofInt 64 ((v.unsigned * (d'.regs.get (.low .rdx .W64)).unsigned) >>> 64)) },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem mulxM32_instrEffect :
    (instrEffect k (.regular .W64 .W32 (.mulx (.low hi .W32) (.low lo .W32) (memR b ix e)))
      dat).All P ↔
    (dat.load (addrM k b ix e dat) .W32 (fun v d' => .done ⟨{ d' with
        regs := (d'.regs.set64 lo ((BitVec.ofInt 32
            (v.unsigned * (d'.regs.get (.low .rdx .W32)).unsigned)).zeroExtend 64)).set64 hi
          ((BitVec.ofInt 32 ((v.unsigned * (d'.regs.get (.low .rdx .W32)).unsigned) >>>
            32)).zeroExtend 64) },
       nextPc k⟩)).All P :=
  Iff.rfl

end Kraken

/-! ## Fetch, decode and dispatch -/

/-- Fetch, VEX decode (map `0F38`), dispatch and the TYPE-13 check of `mulx hi, lo, [b + ix + e]`,
up to the handler, with the operand's effective address. -/
theorem mulxMem_front [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 W : Bool}
    {hi lo b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {bs : List UInt8} (hok : IxOk ix)
    (hsh : AShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX ix)
      (decide (8 ≤ Enc.regNum b)) 2 W (Enc.regNum lo) false 3 ++ [0xf6]) (Enc.regNum hi) b ix e
      [] bs)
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
        .ok (@krAddrIx L kr b ix e ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_mulx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp
          0xF6#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX ix)
      (decide (8 ≤ Enc.regNum b)) 2 W (Enc.regNum lo) false 3 ++ [0xf6]).length ≤ 4 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : (Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) (ixX ix)
      (decide (8 ≤ Enc.regNum b)) 2 W (Enc.regNum lo) false 3 ++ [0xf6]).length ≤
        bs.length := by
    rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, -, hd, hdo, hdec⟩ := decode_vex_m h hrip (.inr rfl)
    (regNum_lt lo) (by decide : 3 < 4) ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega))
    (by decide)
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits d
  have hB : logbitp_bits 0 (bits_of_int d.rex 8) = decide (8 ≤ Enc.regNum b) := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int d.rex 8) = ixX ix := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, -, hregf, hl, hea⟩ :=
    operand_ix h hrip hsh hb hc (bits_of_int d.rex 8) hB hX hok hregs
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

theorem instrSim_mulxM64 : InstrSimFor Enc.encX MulxM64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨hi, lo, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_mulxMem (.inl ⟨rfl, rfl⟩) hbs
  rw [mulxM64_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrM, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iV, iR, hmod3, hea,
    hfde⟩ := mulxMem_front hm hrip hok hsh hbytes hcan hR.regs.1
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

theorem instrSim_mulxM32 : InstrSimFor Enc.encX MulxM32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨hi, lo, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_mulxMem (.inr ⟨rfl, rfl⟩) hbs
  rw [mulxM32_instrEffect] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrM, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hw, iV, iR, hmod3, hea,
    hfde⟩ := mulxMem_front hm hrip hok hsh hbytes hcan hR.regs.1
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

/-- `mulx` with a memory source, at 64 and 32 bits. -/
theorem instrSim_mulxMem : InstrSimFor Enc.encX S_mulxMem :=
  instrSim_or instrSim_mulxM64 instrSim_mulxM32

end KrakenRefinement.Sim.MemSrc
