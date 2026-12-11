import KrakenRefinement.Manual.Sim.LegacyMem
import KrakenRefinement.Manual.Sim.VmovGpr
import KrakenRefinement.Sim.Forms.AddrAny.VexMove
import KrakenRefinement.Sim.Lib.Store32
import KrakenRefinement.Sim.Lib.MovLoad32

/-!
# Stage P3: VEX `vmovd`/`vmovq` with a memory operand over `xstepM`

`vmovd xmm, m32` (`VEX.128.66.0F.W0 6E /r`), `vmovq xmm, m64` (`VEX.128.F3.0F.W0 7E /r`),
`vmovd m32, xmm` (`VEX.128.66.0F.W0 7E /r`) and `vmovq m64, xmm` (`VEX.128.66.0F.W0 D6 /r`) with
any address-size-64 memory operand, under `Enc.encX`:
* the encoder's bytes (`encX_vexMemOf`): stage S7's operand bytes after the VEX prefix and opcode
  (`enc_vexMemAny`);
* Kraken: `vmovIn` loads 4/8 bytes (no alignment check) and zero-extends them into the xmm
  register; `vmovOut` stores the register's low 4/8 bytes;
* the model fails on the bytes (`dispatch_vmov_error`, stage U2), `decodeM` finds no register
  form and `decodeMemM` the memory form (`decode_vexMem`);
* `execMemM` reads or writes the bytes at the model's effective address (`execMemM_run_toXmm`,
  `execMemM_run_fromXmm`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse
open KrakenRefinement.Sim.Vex KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Manual

/-- The four forms. -/
def VexMovMem (i : Instr) : Prop :=
  ∃ (x : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovIn .W32 (.xmm x) (.mem mA)) ∨
    i = .avx .W64 .W128 (.vmovIn .W64 (.xmm x) (.mem mA)) ∨
    i = .avx .W64 .W128 (.vmovOut .W32 (.mem mA) (.xmm x)) ∨
    i = .avx .W64 .W128 (.vmovOut .W64 (.mem mA) (.xmm x))

/-! ## Encoding -/

/-- The bytes of a VEX memory form whose candidate forms are `vexForms … pp opc` with the xmm
register in ModRM.reg. -/
theorem encX_vexMemOf {L : Labels} {c : EncCtx Enc.encX.Hint} {op : AvxOperation .W128}
    {pp : Nat} {opc : UInt8} {x : RegMm} {mA : AddrExpr}
    (hf : Enc.avxForms .W64 c.hint op = (Enc.vecNum (.xmm x) >>= fun r =>
      Enc.memMod .W64 c.hint.1.disp mA >>= fun m =>
        some (Enc.vexForms c.hint.2 1 false 0 false pp opc r m)))
    {bs : List UInt8} (he : Enc.encX.encode L c (.avx .W64 .W128 op) = some bs) :
    Enc.mmNum x < 16 ∧ AOk mA ∧ GShape L c.addr (Enc.vexPrefix c.hint.2.vex3
      (decide (8 ≤ Enc.mmNum x)) (ixX mA.idx) (baseB mA) 1 false 0 false pp ++ [opc])
      (Enc.mmNum x) mA [] bs := by
  have he' := encX_avx he
  rw [hf] at he'
  obtain ⟨hx, he''⟩ := vecNum_xmm_some (f := fun r => (Enc.memMod .W64 c.hint.1.disp mA >>= fun m =>
    some (Enc.vexForms c.hint.2 1 false 0 false pp opc r m)) >>= Enc.firstFit L c.addr)
    (by simpa only [Option.bind_eq_bind, Option.bind_assoc] using he')
  exact ⟨hx, enc_vexMemAny he''⟩

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (x : RegMm) (mA : AddrExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem vmovIn32M_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.vmovIn .W32 (.xmm x) (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA (rngOf k)) .W32 (fun v d' => .done ⟨{ d' with
      zmms := d'.zmms.set512 x ((v.zeroExtend 128).zeroExtend 512) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem vmovIn64M_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.vmovIn .W64 (.xmm x) (.mem mA))) dat).All P ↔
    (dat.load (krAddrAny dat.regs mA (rngOf k)) .W64 (fun v d' => .done ⟨{ d' with
      zmms := d'.zmms.set512 x ((v.zeroExtend 128).zeroExtend 512) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P :=
  Iff.rfl

theorem vmovOut32M_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.vmovOut .W32 (.mem mA) (.xmm x))) dat).All P ↔
    (dat.store (krAddrAny dat.regs mA (rngOf k)) (w := .W32)
      ((dat.zmms.get512 x).extractLsb' 0 32) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  have e : (((dat.zmms.get512 x).take 128).take 32 : BitVec 32) =
      (dat.zmms.get512 x).extractLsb' 0 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, hi]
  rw [← e]; exact Iff.rfl

theorem vmovOut64M_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.vmovOut .W64 (.mem mA) (.xmm x))) dat).All P ↔
    (dat.store (krAddrAny dat.regs mA (rngOf k)) (w := .W64)
      ((dat.zmms.get512 x).extractLsb' 0 64) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  have e : (((dat.zmms.get512 x).take 128).take 64 : BitVec 64) =
      (dat.zmms.get512 x).extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, hi]
  rw [← e]; exact Iff.rfl

end Kraken

/-! ## The decoders -/

/-- The VEX memory body at `p`: the opcode, ModRM (mod ≠ 11) and SIB, VEX.L = 0, VEX.vvvv = 1111b,
for the four patterns (`hform`); `decodeVexBody` finds nothing there. -/
theorem decodeVexMemBody_eq {b : Nat → Option (BitVec 8)} {rex : BitVec 8} {R B : Bool}
    {pp : BitVec 2} {p : Nat} {opc mb sb : BitVec 8} {op : MOp}
    (hopc : b p = some opc) (hm : b (p + 1) = some mb) (hmod : modOf mb ≠ 3)
    (hsib : rmOf mb = 4#3 → b (p + 2) = some sb) (hsb0 : ¬ rmOf mb = 4#3 → sb = 0)
    (hform : (opc = 0x6E ∧ pp = 1 ∧ op = .vmovToXmm false) ∨
      (opc = 0x7E ∧ pp = 2 ∧ op = .vmovToXmm true) ∨
      (opc = 0x7E ∧ pp = 1 ∧ op = .vmovFromXmm false) ∨
      (opc = 0xD6 ∧ pp = 1 ∧ op = .vmovFromXmm true)) :
    decodeVexMemBody b rex R false false 0xF pp p = some (MemDec.mk op .vex 4
      (regNum false R (regOf mb)) rex mb sb (p + 2 + (if rmOf mb = 4 then 1 else 0)) 0 0) ∧
    decodeVexBody b R B false false 0xF pp p = none := by
  have hm3 : ¬ modOf mb = 3#2 := hmod
  unfold decodeVexMemBody decodeVexBody
  simp only [hopc, hm, Option.bind_eq_bind, Option.bind_some]
  by_cases h4 : rmOf mb = 4#3
  · have hs := hsib h4
    rcases hform with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [guard, hm3, h4, hs, Option.pure_def]
  · have hs := hsb0 h4
    subst hs
    rcases hform with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [guard, hm3, h4, Option.pure_def] <;> rfl

theorem rexOf_bits (R X B : Bool) :
    logbitp_bits 0 (rexOf R X B) = B ∧ logbitp_bits 1 (rexOf R X B) = X := by
  cases R <;> cases X <;> cases B <;> decide

/-- `decodeM` and `decodeMemM` on the bytes `VEX(R X B map=1 W=0 vvvv=0 L=0 pp) opc ModRM [SIB] …`
of the four forms. -/
theorem decode_vexMem {b : Nat → Option (BitVec 8)} {vex3 R X B : Bool} {pp : Nat}
    {opc : UInt8} {op : MOp} {mb sb : BitVec 8}
    (hform : (opc = 0x6E ∧ pp = 1 ∧ op = .vmovToXmm false) ∨
      (opc = 0x7E ∧ pp = 2 ∧ op = .vmovToXmm true) ∨
      (opc = 0x7E ∧ pp = 1 ∧ op = .vmovFromXmm false) ∨
      (opc = 0xD6 ∧ pp = 1 ∧ op = .vmovFromXmm true))
    (hP : ∀ j (hj : j < (Enc.vexPrefix vex3 R X B 1 false 0 false pp ++ [opc]).length),
      b j = some ((Enc.vexPrefix vex3 R X B 1 false 0 false pp ++ [opc])[j]).toBitVec)
    (hm : b (Enc.vexPrefix vex3 R X B 1 false 0 false pp ++ [opc]).length = some mb)
    (hmod : modOf mb ≠ 3)
    (hsib : rmOf mb = 4#3 →
      b ((Enc.vexPrefix vex3 R X B 1 false 0 false pp ++ [opc]).length + 1) = some sb)
    (hsb0 : ¬ rmOf mb = 4#3 → sb = 0) :
    decodeM b = none ∧ decodeMemM b = some (MemDec.mk op .vex 4 (regNum false R (regOf mb))
      (rexOf R X B) mb sb ((Enc.vexPrefix vex3 R X B 1 false 0 false pp ++ [opc]).length + 1 +
        (if rmOf mb = 4 then 1 else 0)) 0 0) := by
  have hpp : pp = 1 ∨ pp = 2 := by
    rcases hform with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp [h]
  have hform' : (opc.toBitVec = 0x6E ∧ BitVec.ofNat 2 pp = 1 ∧ op = .vmovToXmm false) ∨
      (opc.toBitVec = 0x7E ∧ BitVec.ofNat 2 pp = 2 ∧ op = .vmovToXmm true) ∨
      (opc.toBitVec = 0x7E ∧ BitVec.ofNat 2 pp = 1 ∧ op = .vmovFromXmm false) ∨
      (opc.toBitVec = 0xD6 ∧ BitVec.ofNat 2 pp = 1 ∧ op = .vmovFromXmm true) := by
    rcases hform with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> simp [h]
  rw [vexPrefix_eq] at hP hm hsib ⊢
  by_cases hc : (!vex3 && 1 == 1 && !X && !B && !false) = true
  · rw [ite_eq_left hc] at hP hm hsib ⊢
    have hXB : X = false ∧ B = false := by
      cases X <;> cases B <;> simp_all
    obtain ⟨rfl, rfl⟩ := hXB
    have h0 := hP 0 (by simp)
    have h1 := hP 1 (by simp)
    have h2 := hP 2 (by simp)
    simp at h0 h1 h2 hm hsib
    have f : (!(vex2b R 0 false pp).toBitVec[7]) = R ∧
        (vex2b R 0 false pp).toBitVec[2] = false ∧
        (vex2b R 0 false pp).toBitVec.extractLsb' 3 4 = 0xF ∧
        (vex2b R 0 false pp).toBitVec.extractLsb' 0 2 = BitVec.ofNat 2 pp := by
      rcases hpp with rfl | rfl <;> cases R <;> decide
    obtain ⟨f1, f2, f3, f4⟩ := f
    obtain ⟨d1, d2⟩ := decodeVexMemBody_eq (rex := rexOf R false false) (B := false) h2 hm hmod
      hsib hsb0 hform'
    refine ⟨?_, ?_⟩
    · simp only [decodeM, h0, Option.bind_eq_bind, Option.bind_some]
      simp [decodeVex, h0, h1, f1, f2, f3, f4]
      simpa using d2
    · simp only [decodeMemM, h0, Option.bind_eq_bind, Option.bind_some]
      simp [decodeVexMem, h0, h1, f1, f2, f3, f4]
      simpa using d1
  · rw [ite_eq_right hc] at hP hm hsib ⊢
    have h0 := hP 0 (by simp)
    have h1 := hP 1 (by simp)
    have h2 := hP 2 (by simp)
    have h3 := hP 3 (by simp)
    simp at h0 h1 h2 h3 hm hsib
    have f : (vex3b1 R X B 1).toBitVec.extractLsb' 0 5 = 1 ∧
        (!(vex3b1 R X B 1).toBitVec[7]) = R ∧
        (!(vex3b1 R X B 1).toBitVec[6]) = X ∧
        (!(vex3b1 R X B 1).toBitVec[5]) = B ∧
        (vex3b2 false 0 false pp).toBitVec[7] = false ∧
        (vex3b2 false 0 false pp).toBitVec[2] = false ∧
        (vex3b2 false 0 false pp).toBitVec.extractLsb' 3 4 = 0xF ∧
        (vex3b2 false 0 false pp).toBitVec.extractLsb' 0 2 = BitVec.ofNat 2 pp := by
      rcases hpp with rfl | rfl <;> cases R <;> cases X <;> cases B <;> decide
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := f
    obtain ⟨d1, d2⟩ := decodeVexMemBody_eq (rex := rexOf R X B) (B := B) h3 hm hmod
      hsib hsb0 hform'
    refine ⟨?_, ?_⟩
    · simp only [decodeM, h0, Option.bind_eq_bind, Option.bind_some]
      have d2' : decodeVexBody b R B false false 15#4 (BitVec.ofNat 2 pp) 3 = none := by
        simpa using d2
      cases X <;> simp_all [decodeVex, guard]
    · simp only [decodeMemM, h0, Option.bind_eq_bind, Option.bind_some]
      simp [decodeVexMem, h0, h1, h2, f1, f2, f3, f4, f5, f6, f7, f8, guard]
      simpa using d1

/-! ## The model fails, the manual semantics intercepts -/

/-- On the bytes of one of the four forms: the model fails, `interceptM` finds nothing, and
`interceptMemM` returns a memory form with the operation `op`, the register `x`, no immediate,
and the model's effective address of the operand at Kraken's address. -/
theorem vmovMem_intercept [SailChoice] [Host] {hints : Nat → Enc.encX.Hint} {s : MachineState}
    {σ : XState} (hR : R Enc.encX hints s σ) {bs : List UInt8}
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    {L : Labels} {a : Int64} (hpa : a.toBitVec = s.pc.toBitVec) {vex3 : Bool} {x : RegMm}
    (hx : Enc.mmNum x < 16) {mA : AddrExpr} (hok : AOk mA) {pp : Nat} {opc : UInt8} {op : MOp}
    (hform : (opc = 0x6E ∧ pp = 1 ∧ op = .vmovToXmm false) ∨
      (opc = 0x7E ∧ pp = 2 ∧ op = .vmovToXmm true) ∨
      (opc = 0x7E ∧ pp = 1 ∧ op = .vmovFromXmm false) ∨
      (opc = 0xD6 ∧ pp = 1 ∧ op = .vmovFromXmm true))
    (hsh : GShape L a (Enc.vexPrefix vex3 (decide (8 ≤ Enc.mmNum x)) (ixX mA.idx) (baseB mA) 1
      false 0 false pp ++ [opc]) (Enc.mmNum x) mA [] bs) :
    ∃ (m : MemDec) (n : Nat), xstep σ = none ∧ interceptM σ = none ∧
      interceptMemM σ = some (s.pc.toBitVec, m) ∧ m.op = op ∧ m.immLen = 0 ∧
      m.reg = BitVec.ofNat 5 (Enc.mmNum x) ∧ m.M + n = bs.length ∧ bs.length ≤ 15 ∧
      (x86_effective_addr .Mode_64bit false ((s.pc.toBitVec + BitVec.ofNat 64 m.M).setWidth 48)
        m.rex (rmOf m.modrm) (modOf m.modrm) m.sib 0#3).run σ =
        .ok (@krAddrAny L s.data.regs mA ⟨a, a + Int64.ofNat bs.length⟩, (n : Int)) σ := by
  have hm := hR.mode
  have hrip := hR.pc.1
  generalize hH : Enc.vexPrefix vex3 (decide (8 ≤ Enc.mmNum x)) (ixX mA.idx) (baseB mA) 1 false 0
    false pp ++ [opc] = H at hsh
  have hHl : H.length ≤ 4 := by rw [← hH, vexPrefix_eq]; split <;> simp
  obtain ⟨hB, hX⟩ := rexOf_bits (decide (8 ≤ Enc.mmNum x)) (ixX mA.idx) (baseB mA)
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip hpa hsh hbytes hcan (rexOf (decide (8 ≤ Enc.mmNum x)) (ixX mA.idx)
      (baseB mA)) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  generalize hmbv : (Enc.modrm md (Enc.mmNum x) (rmG mA)).toBitVec = mb at hmbm hsib hmod3 hreg hea
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  -- the model fails
  have hpp4 : pp < 4 := by
    rcases hform with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  obtain ⟨pf, vp, d, -, -, -, hd, hdo, hdec⟩ := decode_vex_m hm hrip (.inl rfl)
    (by decide : 0 < 16) hpp4 ⟨t, by rw [ht, hH]⟩ hbytes
    (fun j hj => hcan j (by rw [hH] at hj; omega))
    (by rcases hform with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
  rw [hH] at hdec
  have hfde := hdec sN (fun j hj => hcan j (by omega)) hmbm hsib
  rw [ite_eq_left_of_eq_true _ _ (eq_self 1)] at hfde
  obtain ⟨e', σ', h'⟩ := dispatch_vmov_error .Mode_64bit (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 (H.length + 1 + sN)).setWidth 48) pf 0#8 vp mb sb hd
    (opc := opc.toBitVec)
    (by rcases hform with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
    (by rw [hdo.pp]; rcases hform with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
      simp)
    (by rw [hdo.l]; rfl) σ
  have hxn := xstep_none_of_error (hfde.trans h')
  -- the decoders
  have hcb := codeByteM_eq hbytes hcan
  have hsib4 : sN = (if rmOf mb = 4 then 1 else 0) ∧
      (rmOf mb = 4#3 → codeByteM σ s.pc.toBitVec (H.length + 1) = some sb) ∧
      (¬ rmOf mb = 4#3 → sb = 0) := by
    rw [sib_p_rmOf hmod3] at hsib
    rcases hsib with ⟨rfl, h4, rfl⟩ | ⟨rfl, h4, hm4⟩
    · have : ¬ rmOf mb = 4#3 := by simpa using h4
      simp [this]
    · have : rmOf mb = 4#3 := by simpa using h4
      refine ⟨by simp [this], fun _ => ?_, fun h => absurd this h⟩
      simp only [codeByteM, hcan _ (show H.length + 1 ≤ bs.length by omega), ↓reduceIte]
      exact hm4
  obtain ⟨hsN, hsibb, hsb0⟩ := hsib4
  have hmc : codeByteM σ s.pc.toBitVec H.length = some mb := by
    simp only [codeByteM, hcan _ (show H.length ≤ bs.length by omega), ↓reduceIte]
    exact hmbm
  have hmod : modOf mb ≠ 3 := by rw [modOf_get]; exact hmod3
  subst hH
  obtain ⟨hdm, hdmm⟩ := decode_vexMem hform (fun j hj => by
      rw [hcb j (by rw [ht]; simp only [List.length_append] at hj ⊢; omega)]
      congr 2
      simp only [ht]
      exact List.getElem_append_left hj) hmc hmod hsibb hsb0
  obtain ⟨hi, him⟩ := intercept_mem hm hrip hdm hdmm
  have hreg' : regOf mb = BitVec.ofNat 3 (Enc.mmNum x) := by rw [regOf_get]; exact hreg
  refine ⟨_, n, hxn, hi, him, rfl, rfl, by simp only [hreg', regNum_ofNat _ hx], ?_,
    by omega, ?_⟩
  · simp only [← hsN]; omega
  · have := hea _ 0#3 (by rw [hsN]) rfl
    rw [← rmOf_get, ← modOf_get] at this
    exact this

/-! ## The four forms -/

section Post
variable [SailChoice] [Host] {E : Encoder} {hints : Nat → E.Hint} {s s' : MachineState}
  {σ : XState} {Q : MachineState → Prop}

/-- `sim_storeN_rip` (`Sim/Forms/NarrowMem/MemN.lean`) for a step of `xstepM`. -/
theorem sim_storeN_ripM {n : Nat} (hn : n ≤ 8) (hR : R E hints s σ) (he : Encodable E hints)
    {a pc : BitVec 64} {v : BitVec (8 * n)} (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : xstepM σ = some { σ with regs := σ.regs.insert .rip pc, mem := wrN n σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a n v.toInt)
    (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runNM n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runNM_one hrun, hQ, ?_, ?_, sameDom_storeN hwin hd⟩
  · refine R.of_storeN hn hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf ?_) ⟨?_, hcan⟩ ?_
    · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip hR.mode _ rfl
  · exact frame_of_storeN hwin rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end Post

theorem zext_zext_32 (v : BitVec 32) :
    ((v.zeroExtend 128).zeroExtend 512 : BitVec 512) = v.setWidth 512 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [show i < 128 by omega, h]
  · simp [BitVec.getLsbD_of_ge v i (by omega)]

theorem zext_zext_64 (v : BitVec 64) :
    ((v.zeroExtend 128).zeroExtend 512 : BitVec 512) = v.setWidth 512 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · simp [show i < 128 by omega, h]
  · simp [BitVec.getLsbD_of_ge v i (by omega)]

theorem instrSimM_vmovIn32M : InstrSimForM Enc.encX (fun i => ∃ (x : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovIn .W32 (.xmm x) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨x, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, hok, hsh⟩ := encX_vexMemOf (pp := 1) (opc := 0x6e) rfl hbs
  obtain ⟨m, n, hxn, hi, him, hop, h0, hreg, hMn, h15, hea⟩ :=
    vmovMem_intercept hR hbytes hcan (by rw [hpc]; rfl) hx hok (.inl ⟨rfl, rfl, rfl⟩) hsh
  rw [vmovIn32M_instrEffect] at hstep
  obtain ⟨bs1, hl1, hQ, hC⟩ := load32_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hrun := execMemM_run_toXmm hR.mode hR.pc.1 hR.regs.2 m hop (.inr ⟨rfl, rfl⟩) h0 hea
    (by omega) (by rw [hMn]; exact hcan _ (Nat.le_refl _)) hcw
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb
  have hx2 := xstepM_manualMem hxn hi him hrun
  rw [hreg, rbAccN_ofBytes, setZero_zmmVec] at hx2
  exact sim_zmm_ripM hR hx2 hQ rfl (by simp only [zext_zext_32]) rfl rfl rfl
    (by rw [hMn, hlen, hpc]; simp) hC.1

theorem instrSimM_vmovIn64M : InstrSimForM Enc.encX (fun i => ∃ (x : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovIn .W64 (.xmm x) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨x, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, hok, hsh⟩ := encX_vexMemOf (pp := 2) (opc := 0x7e) rfl hbs
  obtain ⟨m, n, hxn, hi, him, hop, h0, hreg, hMn, h15, hea⟩ :=
    vmovMem_intercept hR hbytes hcan (by rw [hpc]; rfl) hx hok (.inr (.inl ⟨rfl, rfl, rfl⟩)) hsh
  rw [vmovIn64M_instrEffect] at hstep
  obtain ⟨bs1, hl1, hQ, hC⟩ := load64_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hrun := execMemM_run_toXmm hR.mode hR.pc.1 hR.regs.2 m hop (.inl ⟨rfl, rfl⟩) h0 hea
    (by omega) (by rw [hMn]; exact hcan _ (Nat.le_refl _)) hcw
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb
  have hx2 := xstepM_manualMem hxn hi him hrun
  rw [hreg, rbAccN_ofBytes, setZero_zmmVec] at hx2
  exact sim_zmm_ripM hR hx2 hQ rfl (by simp only [zext_zext_64]) rfl rfl rfl
    (by rw [hMn, hlen, hpc]; simp) hC.1

theorem instrSimM_vmovOut32M : InstrSimForM Enc.encX (fun i => ∃ (x : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovOut .W32 (.mem mA) (.xmm x))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨x, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, hok, hsh⟩ := encX_vexMemOf (pp := 1) (opc := 0x7e) rfl hbs
  obtain ⟨m, n, hxn, hi, him, hop, h0, hreg, hMn, h15, hea⟩ :=
    vmovMem_intercept hR hbytes hcan (by rw [hpc]; rfl) hx hok
      (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) hsh
  rw [vmovOut32M_instrEffect] at hstep
  obtain ⟨⟨bs4, hl4⟩, hQ, hC⟩ := store32_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hl4 hQ hC
  have hwin := mem_of_loadBytesN hl4
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl4
  have hrun := execMemM_run_fromXmm hR.mode hR.pc.1 hR.regs.2 m hop (.inr ⟨rfl, rfl⟩) h0 hea
    (by omega) (by rw [hMn]; exact hcan _ (Nat.le_refl _)) hcw
  have hx2 := xstepM_manualMem hxn hi him hrun
  rw [hreg, zmmAt_zmmVec] at hx2
  exact sim_storeN_ripM (n := 4) (by decide) hR he hwin hx2 hQ rfl rfl rfl rfl rfl
    (by rw [hMn, hlen, hpc]; simp) hC.1

theorem instrSimM_vmovOut64M : InstrSimForM Enc.encX (fun i => ∃ (x : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovOut .W64 (.mem mA) (.xmm x))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨x, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, hok, hsh⟩ := encX_vexMemOf (pp := 1) (opc := 0xd6) rfl hbs
  obtain ⟨m, n, hxn, hi, him, hop, h0, hreg, hMn, h15, hea⟩ :=
    vmovMem_intercept hR hbytes hcan (by rw [hpc]; rfl) hx hok
      (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))) hsh
  rw [vmovOut64M_instrEffect] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hl8 hQ hC
  have hwin := mem_of_loadBytesN hl8
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl8
  have hrun := execMemM_run_fromXmm hR.mode hR.pc.1 hR.regs.2 m hop (.inl ⟨rfl, rfl⟩) h0 hea
    (by omega) (by rw [hMn]; exact hcan _ (Nat.le_refl _)) hcw
  have hx2 := xstepM_manualMem hxn hi him hrun
  rw [hreg, zmmAt_zmmVec] at hx2
  exact sim_storeN_ripM (n := 8) (by decide) hR he hwin hx2 hQ rfl rfl rfl rfl rfl
    (by rw [hMn, hlen, hpc]; simp) hC.1

/-- `vmovd`/`vmovq` between an xmm register and any address-size-64 memory operand. -/
theorem instrSimM_vexMovMem : InstrSimForM Enc.encX VexMovMem := by
  refine instrSimM_mono (fun i hi => ?_)
    (instrSimM_or instrSimM_vmovIn32M (instrSimM_or instrSimM_vmovIn64M
      (instrSimM_or instrSimM_vmovOut32M instrSimM_vmovOut64M)))
  obtain ⟨x, mA, h | h | h | h⟩ := hi
  · exact .inl ⟨x, mA, h⟩
  · exact .inr (.inl ⟨x, mA, h⟩)
  · exact .inr (.inr (.inl ⟨x, mA, h⟩))
  · exact .inr (.inr (.inr ⟨x, mA, h⟩))

end KrakenRefinement.Manual