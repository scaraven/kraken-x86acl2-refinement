import KrakenRefinement.Sim.Forms.Vex.Mulx
import KrakenRefinement.Model.Forms.Vex.Shx

/-!
# Stage S1: `shlx`, `sarx`, `shrx` with a register source

`shlx`/`sarx`/`shrx d, src, cnt` at 64 bits (`VEX.LZ.{66,F3,F2}.0F38.W1 F7 /r`) and 32 bits
(`.W0`), with `d` in ModRM.reg, a register `src` in ModRM.rm and `cnt` in VEX.vvvv, under
`Enc.encX` (always the `C4` prefix: map `0F38`). Kraken (`Semantics.lean`, `.shlx`/`.shrx`/
`.sarx`) shifts `src` by `cnt` masked to 6 (64 bits) or 5 (32 bits) bits, writes `d` (32-bit writes
zero-extend) and writes no flag. The model (`x86_sarx_shlx_shrx`) does the same (`shx64_run`,
`shx32_run`).

The proof is generic in the VEX.pp value `p` (1 `shlx`, 2 `sarx`, 3 `shrx`) through `shxOp p`;
`ShlxRR64` … `ShrxRR32` are the six forms, every register triple (any of `d`, `src`, `cnt` may
coincide), every address size and hint.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Unary2
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Unary2

namespace KrakenRefinement.Sim.Vex

/-! ## The forms -/

/-- The operation of VEX.pp = `p`: 1 `shlx`, 2 `sarx`, otherwise `shrx`. -/
def shxOp {w : Width} (p : Nat) (d : Reg w) (s : RegOrMem w) (c : Reg w) : Operation w :=
  match p with
  | 1 => .shlx d s c
  | 2 => .sarx d s c
  | _ => .shrx d s c

/-- `shlx`/`sarx`/`shrx` (by `p`) at width `w` with register operands. -/
def ShxRR (p : Nat) (w : Width) (i : Instr) : Prop :=
  ∃ (aw : Width) (d s c : Reg64),
    i = .regular aw w (shxOp p (.low d w) (.reg (.low s w)) (.low c w))

/-- `shlx r64, r64, r64`. -/
def ShlxRR64 (i : Instr) : Prop :=
  ∃ (aw : Width) (d s c : Reg64),
    i = .regular aw .W64 (.shlx (.low d .W64) (.reg (.low s .W64)) (.low c .W64))
/-- `sarx r64, r64, r64`. -/
def SarxRR64 (i : Instr) : Prop :=
  ∃ (aw : Width) (d s c : Reg64),
    i = .regular aw .W64 (.sarx (.low d .W64) (.reg (.low s .W64)) (.low c .W64))
/-- `shrx r64, r64, r64`. -/
def ShrxRR64 (i : Instr) : Prop :=
  ∃ (aw : Width) (d s c : Reg64),
    i = .regular aw .W64 (.shrx (.low d .W64) (.reg (.low s .W64)) (.low c .W64))
/-- `shlx r32, r32, r32`. -/
def ShlxRR32 (i : Instr) : Prop :=
  ∃ (aw : Width) (d s c : Reg64),
    i = .regular aw .W32 (.shlx (.low d .W32) (.reg (.low s .W32)) (.low c .W32))
/-- `sarx r32, r32, r32`. -/
def SarxRR32 (i : Instr) : Prop :=
  ∃ (aw : Width) (d s c : Reg64),
    i = .regular aw .W32 (.sarx (.low d .W32) (.reg (.low s .W32)) (.low c .W32))
/-- `shrx r32, r32, r32`. -/
def ShrxRR32 (i : Instr) : Prop :=
  ∃ (aw : Width) (d s c : Reg64),
    i = .regular aw .W32 (.shrx (.low d .W32) (.reg (.low s .W32)) (.low c .W32))

/-! ## Encoding -/

/-- The bytes of `shxOp p d, s, c` at width `w` (32 or 64; VEX.W = `W`). -/
theorem encX_shx {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) {w : Width} {W : Bool}
    (hW : w = .W64 ∧ W = true ∨ w = .W32 ∧ W = false)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (d s r : Reg64) (bs : List UInt8)
    (he : Enc.encX.encode L c
      (.regular aw w (shxOp p (.low d w) (.reg (.low s w)) (.low r w))) = some bs) :
    bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.regNum d)) false (decide (8 ≤ Enc.regNum s))
      2 W (Enc.regNum r) false p ++ [0xf7, Enc.modrm 3 (Enc.regNum d) (Enc.regNum s)] := by
  simp only [Enc.encX, Enc.encodeX, Enc.encodeAtX] at he
  rcases hp with rfl | rfl | rfl <;> rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [shxOp, Enc.isVexB, ↓reduceIte, Enc.encodeAtVex] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · cases he
        simp only [Enc.bmi2Forms, Enc.bmi2Forms.shxForms, Enc.rmMod, Option.bind_eq_bind,
          Option.bind_some] at hbs'
        exact enc_vexForms_rr (n := Enc.regNum s) hbs'
      · cases he
    · cases he

/-! ## Kraken side -/

theorem mod64_and (n : Nat) : n % 64 = n &&& 0x3f := by
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem mod32_and (n : Nat) : n % 32 = n &&& 0x1f := by
  rw [show (0x1f : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

section Kraken
variable [Host] (k : Nat) (aw : Width) (d s c : Reg64) (dat : MachineData)
  (P : MachineState → Prop)

theorem shx64_instrEffect {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    (instrEffect k (.regular aw .W64 (shxOp p (.low d .W64) (.reg (.low s .W64)) (.low c .W64)))
      dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          (shxRes p (dat.regs.get64 s) ((dat.regs.get64 c).toNat % 64))) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [← get_low64, ← get_low64, mod64_and]
  rcases hp with rfl | rfl | rfl <;> exact Iff.rfl

theorem shx32_instrEffect {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    (instrEffect k (.regular aw .W32 (shxOp p (.low d .W32) (.reg (.low s .W32)) (.low c .W32)))
      dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 d
          ((shxRes p (dat.regs.get (.low s .W32))
            ((dat.regs.get (.low c .W32)).toNat % 32)).zeroExtend 64)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [mod32_and]
  rcases hp with rfl | rfl | rfl <;> exact Iff.rfl

end Kraken

/-! ## The two widths -/

/-- Fetch, decode, dispatch and the TYPE-13 check, up to the handler. -/
theorem shx_fetch [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {vex3 : Bool} {W : Bool} {p : Nat}
    (hp : p = 1 ∨ p = 2 ∨ p = 3) {d s r : Reg64} {bs : List UInt8}
    (hbs : bs = Enc.vexPrefix vex3 (decide (8 ≤ Enc.regNum d)) false (decide (8 ≤ Enc.regNum s))
      2 W (Enc.regNum r) false p ++ [0xf7, Enc.modrm 3 (Enc.regNum d) (Enc.regNum s)])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ (pf : BitVec 52) (vp : BitVec 24) (dc : VexDec),
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ dc.Holds vp ∧
      dc.w = vbit W ∧ dc.pp = BitVec.ofNat 2 p ∧
      vex_vvvv_reg_index .Mode_64bit dc.vvvv = BitVec.ofNat 4 (Enc.regNum r) ∧
      reg_index (_get_modr_m_reg (Enc.modrm 3 (Enc.regNum d) (Enc.regNum s)).toBitVec)
        (bits_of_int dc.rex 8) 2#2 = BitVec.ofNat 4 (Enc.regNum d) ∧
      reg_index (_get_modr_m_r_m (Enc.modrm 3 (Enc.regNum d) (Enc.regNum s)).toBitVec)
        (bits_of_int dc.rex 8) 0#2 = BitVec.ofNat 4 (Enc.regNum s) ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_sarx_shlx_shrx .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf 0#8 vp 0xF7#8
          (Enc.modrm 3 (Enc.regNum d) (Enc.regNum s)).toBitVec 0#8).run σ := by
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 (Enc.regNum d) (Enc.regNum s) (by decide)
  obtain ⟨pf, vp, dc, hadr, hseg, hlck, hd, hdo, hfde⟩ := decode_vex h hrip (.inr rfl)
    (regNum_lt r) (by omega) hbs hb hc (by rw [hmd3]) (by decide)
  obtain ⟨iR, iB⟩ := vex_regIdx hdo.r hdo.b (regNum_lt d) (regNum_lt s) rfl rfl
  refine ⟨pf, vp, dc, hadr, hseg, hd, hdo.w, hdo.pp, by rw [hdo.vvvv, vvvv_index _ (regNum_lt r)],
    by rw [hregf, iR], by rw [hrmf, iB], ?_⟩
  have hpp : dc.pp = 1#2 ∨ dc.pp = 2#2 ∨ dc.pp = 3#2 := by
    rw [hdo.pp]; rcases hp with rfl | rfl | rfl <;> simp
  rw [hfde, ite_eq_right_of_eq_false _ _ (by decide),
    show (0xf7 : UInt8).toBitVec = 0xF7#8 from rfl,
    dispatch_shx _ _ _ _ _ _ _ _ hd (by rw [hdo.l]; rfl) hpp, run_bind, chk_exc_type13_run]

theorem shx_len (vex3 a b : Bool) (W : Bool) (v p : Nat) (m : UInt8) :
    (Enc.vexPrefix vex3 a false b 2 W v false p ++ [0xf7, m]).length ≤ 15 := by
  rw [vexPrefix_eq]; split <;> simp

theorem instrSim_shx64 {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    InstrSimFor Enc.encX (ShxRR p .W64) := by
  intro _ _ hints k i st σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, s, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_shx hp (.inl ⟨rfl, rfl⟩) _ _ aw d s r bs hbs
  rw [shx64_instrEffect _ _ _ _ _ _ _ hp] at hstep
  obtain ⟨pf, vp, dc, hadr, hseg, hd, hw, hpp, iV, iR, iM, hfde⟩ :=
    shx_fetch hR.mode hR.pc.1 hp hbs' hbytes hcan
  have hrun := hfde.trans (shx64_run hR.mode bs.length (by rw [hbs']; exact shx_len ..) hcan
    hadr hseg hd hw hp hpp (by rw [(modrm_fields_any 3 _ _ (by decide)).1])
    (by rw [iM, regOfIdx_ofNat_regNum]; exact hR.regs.1 s)
    (by rw [iV, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [iR, regOfIdx_ofNat_regNum] at hrun
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_shx32 {p : Nat} (hp : p = 1 ∨ p = 2 ∨ p = 3) :
    InstrSimFor Enc.encX (ShxRR p .W32) := by
  intro _ _ hints k i st σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, s, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_shx hp (.inr ⟨rfl, rfl⟩) _ _ aw d s r bs hbs
  rw [shx32_instrEffect _ _ _ _ _ _ _ hp, get_low32, get_low32] at hstep
  obtain ⟨pf, vp, dc, hadr, hseg, hd, hw, hpp, iV, iR, iM, hfde⟩ :=
    shx_fetch hR.mode hR.pc.1 hp hbs' hbytes hcan
  have hrun := hfde.trans (shx32_run hR.mode bs.length (by rw [hbs']; exact shx_len ..) hcan
    hadr hseg hd hw hp hpp (by rw [(modrm_fields_any 3 _ _ (by decide)).1])
    (by rw [iM, regOfIdx_ofNat_regNum]; exact hR.regs.1 s)
    (by rw [iV, regOfIdx_ofNat_regNum]; exact hR.regs.1 r))
  rw [iR, regOfIdx_ofNat_regNum] at hrun
  have e : ∀ x : BitVec 64, (x.setWidth 32).toNat % 32 = x.toNat % 32 := fun x => by
    simp
  rw [e] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  exact sim_gpr_rip hR d hrun hQ rfl rfl rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

/-! ## The six forms -/

theorem instrSim_shlxRR64 : InstrSimFor Enc.encX ShlxRR64 := instrSim_shx64 (.inl rfl)
theorem instrSim_sarxRR64 : InstrSimFor Enc.encX SarxRR64 := instrSim_shx64 (.inr (.inl rfl))
theorem instrSim_shrxRR64 : InstrSimFor Enc.encX ShrxRR64 := instrSim_shx64 (.inr (.inr rfl))
theorem instrSim_shlxRR32 : InstrSimFor Enc.encX ShlxRR32 := instrSim_shx32 (.inl rfl)
theorem instrSim_sarxRR32 : InstrSimFor Enc.encX SarxRR32 := instrSim_shx32 (.inr (.inl rfl))
theorem instrSim_shrxRR32 : InstrSimFor Enc.encX ShrxRR32 := instrSim_shx32 (.inr (.inr rfl))

end KrakenRefinement.Sim.Vex
