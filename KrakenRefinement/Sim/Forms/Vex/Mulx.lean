import KrakenRefinement.Sim.Forms.Vex.Padd
import KrakenRefinement.Sim.Forms.Unary2.Mul
import KrakenRefinement.Sim.Lib.Pop
import KrakenRefinement.Model.Forms.Vex.Mulx

/-!
# C-4 `mulx` with a register source (EXTEND-ABC §1.5)

`mulx hi, lo, src` at 64 bits (`VEX.LZ.F2.0F38.W1 F6 /r`) and 32 bits (`.W0`), with `hi` in
ModRM.reg, `lo` in VEX.vvvv and a register `src` in ModRM.rm, under `Enc.encX` (always the `C4`
prefix: map `0F38`). Kraken (`Sem:763-769`) multiplies `src` by `rdx` at the width (unsigned),
writes the low half to `lo` and then the high half to `hi` (so `hi` wins when the two are the same
register), and writes no flag; 32-bit writes zero-extend. The model (`x86_mulx`) writes the same two
registers in the same order (`mulx64_run`, `mulx32_run`).

`MulxRR` (both widths, every register triple, including `hi = lo`) and `instrSim_mulxRR`. The
memory source (`mulx hi, lo, [m]`) is not here.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Unary2
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Unary2

namespace KrakenRefinement.Sim.Vex

/-! ## The forms -/

/-- `mulx` with a 64-bit register source. -/
def Mulx64 (i : Instr) : Prop :=
  ∃ (aw : Width) (hi lo r : Reg64),
    i = .regular aw .W64 (.mulx (.low hi .W64) (.low lo .W64) (.reg (.low r .W64)))

/-- `mulx` with a 32-bit register source. -/
def Mulx32 (i : Instr) : Prop :=
  ∃ (aw : Width) (hi lo r : Reg64),
    i = .regular aw .W32 (.mulx (.low hi .W32) (.low lo .W32) (.reg (.low r .W32)))

/-- `mulx` with a register source, at 64 or 32 bits. -/
def MulxRR (i : Instr) : Prop := Mulx64 i ∨ Mulx32 i

/-! ## Encoding -/

theorem encX_mulx_raw {L : Labels} {c : EncCtx Enc.encX.Hint} {aw w : Width} {hi lo : Reg w}
    {src : RegOrMem w} {bs : List UInt8}
    (h : Enc.encX.encode L c (.regular aw w (.mulx hi lo src)) = some bs) :
    Enc.mulxForms aw c.hint hi lo src >>= Enc.firstFit L c.addr = some bs := by
  simp only [Enc.encX, Enc.encodeX, Enc.encodeAtX, Enc.isVexB, ↓reduceIte, Enc.encodeAtVex] at h
  split at h
  · rename_i bs' hbs'; split at h
    · cases h; exact hbs'
    · cases h
  · cases h

theorem regNum_lt (r : Reg64) : Enc.regNum r < 16 := by cases r <;> decide

/-- The bytes of `mulx hi, lo, r` at width `w` (32 or 64; VEX.W = `W`). -/
theorem encX_mulx {w : Width} {W : Bool} (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (hi lo r : Reg64) (bs : List UInt8)
    (he : Enc.encX.encode L c
      (.regular aw w (.mulx (.low hi w) (.low lo w) (.reg (.low r w)))) = some bs) :
    bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.regNum hi)) false (decide (8 ≤ Enc.regNum r))
      2 W (Enc.regNum lo) false 3 ++ [0xf6, Enc.modrm 3 (Enc.regNum hi) (Enc.regNum r)] := by
  have he' := encX_mulx_raw he
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Enc.mulxForms, Enc.rmMod, Option.bind_eq_bind, Option.bind_some] at he'
    exact enc_vexForms_rr (n := Enc.regNum r) he'

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (hi lo r : Reg64) (dat : MachineData)
  (P : MachineState → Prop)

theorem mulx64_instrEffect :
    (instrEffect k (.regular aw .W64 (.mulx (.low hi .W64) (.low lo .W64) (.reg (.low r .W64))))
      dat).All P ↔
    P ⟨{ dat with
        regs := (dat.regs.set64 lo (BitVec.ofInt 64
            ((dat.regs.get64 r).unsigned * (dat.regs.get64 .rdx).unsigned))).set64 hi
          (BitVec.ofInt 64
            (((dat.regs.get64 r).unsigned * (dat.regs.get64 .rdx).unsigned) >>> 64)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64]
  exact Iff.rfl

theorem mulx32_instrEffect :
    (instrEffect k (.regular aw .W32 (.mulx (.low hi .W32) (.low lo .W32) (.reg (.low r .W32))))
      dat).All P ↔
    P ⟨{ dat with
        regs := (dat.regs.set64 lo ((BitVec.ofInt 32
            ((dat.regs.get (.low r .W32)).unsigned *
              (dat.regs.get (.low .rdx .W32)).unsigned)).zeroExtend 64)).set64 hi
          ((BitVec.ofInt 32 (((dat.regs.get (.low r .W32)).unsigned *
            (dat.regs.get (.low .rdx .W32)).unsigned) >>> 32)).zeroExtend 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

end Kraken

theorem krMulLo64 (a b : BitVec 64) : BitVec.ofInt 64 (a.unsigned * b.unsigned) = a * b := by
  rw [BitVec.unsigned, BitVec.unsigned,
    show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

theorem krMulLo32 (a b : BitVec 32) :
    (BitVec.ofInt 32 (a.unsigned * b.unsigned)).zeroExtend 64 = (a * b).setWidth 64 := by
  rw [BitVec.unsigned, BitVec.unsigned,
    show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

theorem mulHi64_comm (a b : BitVec 64) : mulHi64 a b = mulHi64 b a := by
  simp only [mulHi64, Nat.mul_comm]

theorem mulHi32_comm (a b : BitVec 32) : mulHi32 a b = mulHi32 b a := by
  simp only [mulHi32, Nat.mul_comm]

/-! ## The two widths -/

/-- The common part of the two widths: fetch, decode, dispatch and the TYPE-13 check, up to the
handler. -/
theorem mulx_fetch [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {vex3 : Bool} {W : Bool} {hi lo r : Reg64}
    {bs : List UInt8}
    (hbs : bs = Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum hi)) false (decide (8 ≤ Enc.regNum r))
      2 W (Enc.regNum lo) false 3 ++ [0xf6, Enc.modrm 3 (Enc.regNum hi) (Enc.regNum r)])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ (pf : BitVec 52) (vp : BitVec 24) (d : VexDec),
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ d.Holds vp ∧
      d.w = vbit W ∧
      vex_vvvv_reg_index .Mode_64bit d.vvvv = BitVec.ofNat 4 (Enc.regNum lo) ∧
      reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum hi) (Enc.regNum r)).toBitVec)
        (bits_of_int d.rex 8) 2#2 = BitVec.ofNat 4 (Enc.regNum hi) ∧
      reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum hi) (Enc.regNum r)).toBitVec)
        (bits_of_int d.rex 8) 0#2 = BitVec.ofNat 4 (Enc.regNum r) ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_mulx .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf
          0#8 vp 0xF6#8 (Enc.modrm 3 (Enc.regNum hi) (Enc.regNum r)).toBitVec 0#8).run σ := by
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 (Enc.regNum hi) (Enc.regNum r) (by decide)
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hfde⟩ := decode_vex h hrip (.inr rfl)
    (regNum_lt lo) (by decide) hbs hb hc (by rw [hmd3]) (by decide)
  obtain ⟨iR, iB⟩ := vex_regIdx hdo.r hdo.b (regNum_lt hi) (regNum_lt r) rfl rfl
  refine ⟨pf, vp, d, hadr, hseg, hd, hdo.w, by rw [hdo.vvvv, vvvv_index _ (regNum_lt lo)],
    by rw [hregf, iR], by rw [hrmf, iB], ?_⟩
  rw [hfde, ite_eq_right_of_eq_false _ _ (by decide),
    show (0xf6 : UInt8).toBitVec = 0xF6#8 from rfl,
    dispatch_mulx _ _ _ _ _ _ _ _ hd (by rw [hdo.l]; rfl) (by rw [hdo.pp]), run_bind,
    chk_exc_type13_run]

theorem mulx_len (vex3 a b : Bool) (W : Bool) (v : Nat) (m : UInt8) :
    (Enc.vexPrefix vex3 a false b 2 W v false 3 ++ [0xf6, m]).length ≤ 15 := by
  rw [vexPrefix_eq]; split <;> simp

theorem instrSim_mulx64 : InstrSimFor Enc.encX Mulx64 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, hi, lo, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_mulx (.inl ⟨rfl, rfl⟩) _ _ aw hi lo r bs hbs
  rw [mulx64_instrEffect, krMulLo64, krMulHi64] at hstep
  obtain ⟨pf, vp, d, hadr, hseg, hd, hw, iV, iR, iM, hfde⟩ :=
    mulx_fetch hR.mode hR.pc.1 hbs' hbytes hcan
  have hrun := hfde.trans (mulx64_run hR.mode bs.length (by rw [hbs']; exact mulx_len ..) hcan
    hadr hseg hd hw (by rw [(modrm_fields_any 3 _ _ (by decide)).1]) (hR.regs.1 .rdx)
    (by rw [iM, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [iV, iR, regOfIdx_ofNat_regNum, regOfIdx_ofNat_regNum, mulHi64_comm,
    BitVec.mul_comm] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr2_rip hR lo hi hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_mulx32 : InstrSimFor Enc.encX Mulx32 := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, hi, lo, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_mulx (.inr ⟨rfl, rfl⟩) _ _ aw hi lo r bs hbs
  rw [mulx32_instrEffect, get_low32, get_low32, krMulLo32, krMulHi32] at hstep
  obtain ⟨pf, vp, d, hadr, hseg, hd, hw, iV, iR, iM, hfde⟩ :=
    mulx_fetch hR.mode hR.pc.1 hbs' hbytes hcan
  have hrun := hfde.trans (mulx32_run hR.mode bs.length (by rw [hbs']; exact mulx_len ..) hcan
    hadr hseg hd hw (by rw [(modrm_fields_any 3 _ _ (by decide)).1]) (hR.regs.1 .rdx)
    (by rw [iM, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [iV, iR, regOfIdx_ofNat_regNum, regOfIdx_ofNat_regNum, mulHi32_comm,
    BitVec.mul_comm] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr2_rip hR lo hi hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-- `mulx` with a register source, at 64 and 32 bits. -/
theorem instrSim_mulxRR : InstrSimFor Enc.encX MulxRR :=
  instrSim_or instrSim_mulx64 instrSim_mulx32

end KrakenRefinement.Sim.Vex
