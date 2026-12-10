import KrakenRefinement.Manual.Sim.Vmovq
import KrakenRefinement.Sim.Forms.Vex.Mulx
import KrakenRefinement.Sim.Forms.Vex.Rorx

/-!
# Stage U2: VEX `vmovd`/`vmovq` between a general register and an xmm register, over `xstepM`

`vmovd x, r32` / `vmovq x, r64` (`VEX.128.66.0F.W0/W1 6E /r`, Kraken `vmovIn`) and `vmovd r32, x`
/ `vmovq r64, x` (`VEX.128.66.0F.W0/W1 7E /r`, Kraken `vmovOut`), the xmm register in ModRM.reg
and the general register in ModRM.rm, behind a `C5` (W0 only) or `C4` prefix, under `Enc.encX`.
* the model fails on these bytes (`dispatch_vmov_error`);
* `decodeM` intercepts them as `.vmovToXmm W` / `.vmovFromXmm W`; `execM` reads or writes the
  general register through the model's `rgfi`/`write_rgfi` (`execM_run_toXmm`,
  `execM_run_fromXmm`): SDM `VMOVD`/`VMOVQ`, the xmm destination's bits above 31 or 63 cleared, a
  32-bit general destination zero-extended;
* Kraken: `vmovIn` zero-extends the general register's value into the xmm register, `vmovOut`
  writes the xmm register's low bits to the general register (`Reg64s.set` zero-extends at 32).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse
open KrakenRefinement.Sim.Vex

namespace KrakenRefinement.Manual

/-- `vmovd`/`vmovq` between a 32/64-bit general register and an xmm register (any address
size). -/
def VexMovGpr (i : Instr) : Prop :=
  ∃ (aw : Width) (x : RegMm) (r : Reg64),
    i = .avx aw .W128 (.vmovIn .W32 (.xmm x) (.reg (.low r .W32))) ∨
    i = .avx aw .W128 (.vmovIn .W64 (.xmm x) (.reg (.low r .W64))) ∨
    i = .avx aw .W128 (.vmovOut .W32 (.reg (.low r .W32)) (.xmm x)) ∨
    i = .avx aw .W128 (.vmovOut .W64 (.reg (.low r .W64)) (.xmm x))

/-! ## Encoding -/

theorem enc_vexForms_reg {L : Labels} {ad : Int64} {vh : Enc.VexHint} {W : Bool} {opc : UInt8}
    {reg : Nat} {w : Width} {r : Reg64} (hw : w = .W64 ∨ w = .W32) {bs : List UInt8}
    (he : some (Enc.vexForms vh 1 W 0 false 1 opc reg (Enc.regMod (Reg.low r w))) >>=
      Enc.firstFit L ad = some bs) :
    bs = Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) false (decide (8 ≤ Enc.regNum r)) 1 W 0 false 1 ++
      [opc, Enc.modrm 3 reg (Enc.regNum r)] := by
  have e : Enc.vexForms vh 1 W 0 false 1 opc reg (Enc.regMod (Reg.low r w)) =
      Enc.vexForms vh 1 W 0 false 1 opc reg (Enc.vecMod (Enc.regNum r)) := by
    simp [Enc.vexForms, Enc.regMod, Enc.vecMod, regCode_low_num hw]
  rw [e] at he
  exact enc_vexForms_rr he

/-- The bytes of the four forms: opcode `6E` (`vmovIn`) or `7E` (`vmovOut`), VEX.W the width. -/
theorem encX_vmovGpr {n : Width} {W : Bool} (hn : n = .W64 ∧ W = true ∨ n = .W32 ∧ W = false)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (x : RegMm) (r : Reg64) (bs : List UInt8) :
    (Enc.encX.encode L c (.avx aw .W128 (.vmovIn n (.xmm x) (.reg (.low r n)))) = some bs →
      Enc.mmNum x < 16 ∧ bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.mmNum x)) false
        (decide (8 ≤ Enc.regNum r)) 1 W 0 false 1 ++ [0x6e, Enc.modrm 3 (Enc.mmNum x) (Enc.regNum r)]) ∧
    (Enc.encX.encode L c (.avx aw .W128 (.vmovOut n (.reg (.low r n)) (.xmm x))) = some bs →
      Enc.mmNum x < 16 ∧ bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.mmNum x)) false
        (decide (8 ≤ Enc.regNum r)) 1 W 0 false 1 ++ [0x7e, Enc.modrm 3 (Enc.mmNum x) (Enc.regNum r)]) := by
  have hw : n = .W64 ∨ n = .W32 := by rcases hn with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  constructor <;> intro he <;> have he' := encX_avx he <;>
  · cases hx : Enc.vecNum (AvxReg.xmm x) with
    | none => rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [Enc.avxForms, Enc.u2Forms]
    | some nx =>
      obtain ⟨rfl, hx'⟩ := vecNum_xmm hx
      refine ⟨hx', ?_⟩
      rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [Enc.avxForms, Enc.u2Forms, hx, Option.bind_eq_bind, Option.bind_some] at he'
        exact enc_vexForms_reg hw (by simpa using he')

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (x : RegMm) (r : Reg64) (dat : MachineData)
  (P : MachineState → Prop)

theorem vmovIn64_instrEffect :
    (instrEffect k (.avx aw .W128 (.vmovIn .W64 (.xmm x) (.reg (.low r .W64)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 x ((dat.regs.get64 r).setWidth 512) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have e : (((dat.regs.get (.low r .W64)).zeroExtend 128).zeroExtend 512 : BitVec 512) =
      (dat.regs.get64 r).setWidth 512 := by
    rw [get_low64]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.zeroExtend_eq_setWidth]
    by_cases h : i < 64
    · simp [show i < 128 by omega]
    · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]
  rw [← e]; exact Iff.rfl

theorem vmovIn32_instrEffect :
    (instrEffect k (.avx aw .W128 (.vmovIn .W32 (.xmm x) (.reg (.low r .W32)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 x (((dat.regs.get64 r).extractLsb' 0 32).setWidth 512) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have e : (((dat.regs.get (.low r .W32)).zeroExtend 128).zeroExtend 512 : BitVec 512) =
      ((dat.regs.get64 r).extractLsb' 0 32).setWidth 512 := by
    rw [get_low32]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h : i < 32
    · simp [show i < 128 by omega]
    · simp [h]
  rw [← e]; exact Iff.rfl

theorem vmovOut64_instrEffect :
    (instrEffect k (.avx aw .W128 (.vmovOut .W64 (.reg (.low r .W64)) (.xmm x))) dat).All P ↔
    P ⟨{ dat with regs := dat.regs.set64 r ((dat.zmms.get512 x).extractLsb' 0 64) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have e : (((dat.zmms.get512 x).take 128).take 64 : BitVec 64) =
      (dat.zmms.get512 x).extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, hi]
  rw [← e]; exact Iff.rfl

theorem vmovOut32_instrEffect :
    (instrEffect k (.avx aw .W128 (.vmovOut .W32 (.reg (.low r .W32)) (.xmm x))) dat).All P ↔
    P ⟨{ dat with regs := (dat.regs.set64 r
          ((((dat.zmms.get512 x).extractLsb' 0 64).extractLsb' 0 32).setWidth 64)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have e : ((((dat.zmms.get512 x).take 128).take 32).zeroExtend 64 : BitVec 64) =
      (((dat.zmms.get512 x).extractLsb' 0 64).extractLsb' 0 32).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.take, BitVec.getLsbD_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_extractLsb']
    by_cases h : i < 32 <;> simp [h, show i < 128 by omega, show i < 64 by omega]
  rw [← e]; exact Iff.rfl

end Kraken

/-! ## Model side -/

variable [SailChoice]

omit [SailChoice] in
theorem faultM_user' (d : MDec) : faultM d (#v[0x8005_0033, 0, 0, 0, 0x620, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0] : Vector (BitVec 64) 17)[0] (#v[0x8005_0033, 0, 0, 0, 0x620, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0] : Vector (BitVec 64) 17)[4] = false := faultM_user d

/-- `execM` of `vmovd`/`vmovq xmm, r` under `UserMode64`. -/
theorem execM_run_toXmm {σ : XState} (hU : UserMode64 σ) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (pc : BitVec 64) (d : MDec) {w64 : Bool}
    (hop : d.op = .vmovToXmm w64) {v : BitVec 64}
    (hg : gprGet? σ.regs (regOfIdx (d.rm.setWidth 4)) = some v) :
    (execM pc d).run σ = .ok () { σ with regs := ((σ.regs.insert .zmms
      (if w64 then setZero Z d.reg v else setZero Z d.reg (v.extractLsb' 0 32))).insert .rip
      (pc + BitVec.ofNat 64 d.len)) } := by
  simp only [execM, run_bind, readReg_run hU.ctrs, faultM_user', Bool.false_eq_true, ↓reduceIte,
    hop, rgfi_run, hg, readReg_run hz]
  cases w64 <;> simp only [Bool.false_eq_true, ↓reduceIte, writeReg_run, run_bind]

/-- `execM` of `vmovd`/`vmovq r, xmm` under `UserMode64`. -/
theorem execM_run_fromXmm {σ : XState} (hU : UserMode64 σ) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (pc : BitVec 64) (d : MDec) {w64 : Bool}
    (hop : d.op = .vmovFromXmm w64) :
    (execM pc d).run σ = .ok () { σ with regs := ((gprSet σ.regs (regOfIdx (d.rm.setWidth 4))
      (if w64 then (zmmAt Z d.reg).extractLsb' 0 64
        else (((zmmAt Z d.reg).extractLsb' 0 64).extractLsb' 0 32).setWidth 64)).insert .rip
      (pc + BitVec.ofNat 64 d.len)) } := by
  simp only [execM, run_bind, readReg_run hU.ctrs, faultM_user', Bool.false_eq_true, ↓reduceIte,
    hop, readReg_run hz, write_rgfi_run _ _ hU.log_register_writes, writeReg_run]

section Post
variable [Host] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState} {σ : XState}
  {Q : MachineState → Prop}

/-- `sim_gpr_rip` (`Sim/Bridge/Post.lean`) for a step of `xstepM`. -/
theorem sim_gpr_ripM (hR : R E hints s σ) (d : Reg64) {v pc : BitVec 64}
    (hrun : xstepM σ = some { σ with regs := (gprSet σ.regs d v).insert .rip pc })
    (hQ : Q s') (hregs : s'.data.regs = s.data.regs.set64 d v) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hdmem : s'.data.dmem = s.data.dmem) (hpc : pc = s'.pc.toBitVec)
    (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runNM n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runNM_one hrun, hQ, ?_, ?_, fun a => by rw [hdmem]⟩
  · refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ hdmem rfl ?_
    · refine RegsAgree.set hR.regs d _ hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide), get?_zmms_gprSet]
    · rw [get?_insert_ne (by decide), rflags_gprSet]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_gpr_rip hR.mode d _ _ rfl
  · refine frame_of_regs rfl (fun q hq => ?_) hf
      (by rw [get?_insert_ne (by decide), rflags_gprSet]; exact hf) rfl
    exact frame_gpr_rip _ d _ _ (gpr_ne_of_not_tracked hq d).symm (Model.not_tracked_ne hq).2

end Post

/-- The model fails on the bytes of the four forms, and `interceptM` decodes them. -/
theorem vmovGpr_intercept [Host] {hints : Nat → Enc.encX.Hint} {s : MachineState} {σ : XState}
    (hR : R Enc.encX hints s σ) {bs : List UInt8}
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    {vex3 W : Bool} {xn rn : Nat} (hx : xn < 16) (hr : rn < 16) {opc : UInt8} {op : MOp}
    (hopc : opc = 0x6e ∧ op = .vmovToXmm W ∨ opc = 0x7e ∧ op = .vmovFromXmm W)
    (hbs : bs = Enc.vexPrefix vex3 (decide (8 ≤ xn)) false (decide (8 ≤ rn)) 1 W 0 false 1 ++
      [opc, Enc.modrm 3 xn rn]) :
    xstep σ = none ∧ interceptM σ = some (s.pc.toBitVec, vexD op 4 xn rn 0 0 bs.length) := by
  have hHl : bs.length ≤ 5 := by rw [hbs, vexPrefix_eq]; split <;> simp
  obtain ⟨hmd3, -, -⟩ := modrm_fields_any 3 xn rn (by decide)
  have hop' : opc.toBitVec = 0x6E#8 ∨ opc.toBitVec = 0x7E#8 := by
    rcases hopc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  obtain ⟨pf, vp, dc, -, -, -, hd, hdo, hfde⟩ := decode_vex hR.mode hR.pc.1 (.inl rfl) (vvvv := 0)
    (by decide) (by decide) hbs hbytes hcan (by rw [hmd3])
    (by rcases hop' with h | h <;> rw [h] <;> decide)
  refine ⟨?_, ?_⟩
  · obtain ⟨e', σ', h'⟩ := dispatch_vmov_error .Mode_64bit (s.pc.toBitVec.setWidth 48)
      ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48) pf 0#8 vp
      (Enc.modrm 3 xn rn).toBitVec 0#8 hd (opc := opc.toBitVec) (by rcases hop' with h | h <;> simp [h])
      (by rw [hdo.pp]; simp) (by rw [hdo.l]; rfl) σ
    rw [ite_eq_left_of_eq_true _ _ (eq_self 1)] at hfde
    exact xstep_none_of_error (hfde.trans h')
  have hcb := codeByteM_eq hbytes hcan
  obtain ⟨P, hP, hPl, hdecM⟩ := decodeM_vex (b := codeByteM σ s.pc.toBitVec) (tail := [])
    (v := 0) (pp := 1) (by decide) (by decide) (by simpa using hbs) hcb
  simp only [List.length_nil, Nat.add_zero] at hPl
  have hpre : (Enc.vexPrefix vex3 (decide (8 ≤ xn)) false (decide (8 ≤ rn)) 1 W 0 false
      1).length = P := by
    have := congrArg List.length hbs; simp at this; omega
  have b0 : codeByteM σ s.pc.toBitVec P = some opc.toBitVec := by
    rw [hcb P (by omega)]; congr 2; simp only [hbs]
    rw [List.getElem_append_right (by omega)]
    simp [hpre]
  have b1 : codeByteM σ s.pc.toBitVec (P + 1) = some (Enc.modrm 3 xn rn).toBitVec := by
    rw [hcb (P + 1) (by omega)]; congr 2; simp only [hbs]
    rw [List.getElem_append_right (by omega)]
    simp [hpre]
  obtain ⟨m1, -, m3, m4⟩ := modrm_dec xn rn hx hr
  have hdm : decodeM (codeByteM σ s.pc.toBitVec) = some (vexD op 4 xn rn 0 0 bs.length) := by
    rw [hdecM, hPl]
    rcases hopc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [vexD, decodeVexBody, b0, b1, Option.bind_eq_bind, Option.bind_some, m1, m3, m4]
      simp +decide [guard]
  exact interceptM_eq hR.mode hR.pc.1 hdm (by simp only [vexD]; omega)
    (by simp only [vexD]; exact hcan _ (Nat.le_refl _))

omit [SailChoice] in
theorem setWidth4_ofNat5 (n : Nat) (hn : n < 16) :
    (BitVec.ofNat 5 n).setWidth 4 = BitVec.ofNat 4 n := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 16, a.val = n := ⟨⟨n, hn⟩, rfl⟩
  revert a; decide

omit [SailChoice] in
/-- `vmovd`/`vmovq` between general and xmm registers. -/
theorem instrSimM_vexMovGpr : InstrSimForM Enc.encX VexMovGpr := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, x, r, hi⟩ := hS
  have hrn := regNum_lt r
  have hix : regOfIdx ((BitVec.ofNat 5 (Enc.regNum r)).setWidth 4) = r := by
    rw [setWidth4_ofNat5 _ hrn, regOfIdx_ofNat_regNum]
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk (i := i) hpc he hR
  have hpcl : s.pc.toBitVec + BitVec.ofNat 64 bs.length =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by rw [hlen, hpc]; simp
  rcases hi with rfl | rfl | rfl | rfl
  · obtain ⟨hx, hb⟩ := (encX_vmovGpr (.inr ⟨rfl, rfl⟩) _ _ aw x r bs).1 hbs
    obtain ⟨hn, hI⟩ := vmovGpr_intercept hR hbytes hcan hx hrn (.inl ⟨rfl, rfl⟩) hb
    rw [vmovIn32_instrEffect] at hstep
    have hrun := execM_run_toXmm hR.mode hR.regs.2 s.pc.toBitVec
      (vexD (.vmovToXmm false) 4 (Enc.mmNum x) (Enc.regNum r) 0 0 bs.length) rfl
      (by simp only [vexD, hix]; exact hR.regs.1 r)
    simp only [vexD, Bool.false_eq_true, ↓reduceIte, setZero_zmmVec] at hrun
    exact sim_zmm_ripM hR (xstepM_manual hn hI hrun) hstep.1 rfl rfl rfl rfl rfl hpcl hstep.2.1
  · obtain ⟨hx, hb⟩ := (encX_vmovGpr (.inl ⟨rfl, rfl⟩) _ _ aw x r bs).1 hbs
    obtain ⟨hn, hI⟩ := vmovGpr_intercept hR hbytes hcan hx hrn (.inl ⟨rfl, rfl⟩) hb
    rw [vmovIn64_instrEffect] at hstep
    have hrun := execM_run_toXmm hR.mode hR.regs.2 s.pc.toBitVec
      (vexD (.vmovToXmm true) 4 (Enc.mmNum x) (Enc.regNum r) 0 0 bs.length) rfl
      (by simp only [vexD, hix]; exact hR.regs.1 r)
    simp only [vexD, ↓reduceIte, setZero_zmmVec] at hrun
    exact sim_zmm_ripM hR (xstepM_manual hn hI hrun) hstep.1 rfl rfl rfl rfl rfl hpcl hstep.2.1
  · obtain ⟨hx, hb⟩ := (encX_vmovGpr (.inr ⟨rfl, rfl⟩) _ _ aw x r bs).2 hbs
    obtain ⟨hn, hI⟩ := vmovGpr_intercept hR hbytes hcan hx hrn (.inr ⟨rfl, rfl⟩) hb
    rw [vmovOut32_instrEffect] at hstep
    have hrun := execM_run_fromXmm hR.mode hR.regs.2 s.pc.toBitVec
      (vexD (.vmovFromXmm false) 4 (Enc.mmNum x) (Enc.regNum r) 0 0 bs.length) rfl
    simp only [vexD, hix, Bool.false_eq_true, ↓reduceIte, zmmAt_zmmVec] at hrun
    exact sim_gpr_ripM hR r (xstepM_manual hn hI hrun) hstep.1 rfl rfl rfl rfl rfl hpcl hstep.2.1
  · obtain ⟨hx, hb⟩ := (encX_vmovGpr (.inl ⟨rfl, rfl⟩) _ _ aw x r bs).2 hbs
    obtain ⟨hn, hI⟩ := vmovGpr_intercept hR hbytes hcan hx hrn (.inr ⟨rfl, rfl⟩) hb
    rw [vmovOut64_instrEffect] at hstep
    have hrun := execM_run_fromXmm hR.mode hR.regs.2 s.pc.toBitVec
      (vexD (.vmovFromXmm true) 4 (Enc.mmNum x) (Enc.regNum r) 0 0 bs.length) rfl
    simp only [vexD, hix, ↓reduceIte, zmmAt_zmmVec] at hrun
    exact sim_gpr_ripM hR r (xstepM_manual hn hI hrun) hstep.1 rfl rfl rfl rfl rfl hpcl hstep.2.1

end KrakenRefinement.Manual
