import KrakenRefinement.Manual.Sim.VexDecode
import KrakenRefinement.Manual.Sim.Zmm
import KrakenRefinement.Manual.Agree
import KrakenRefinement.Sim.Forms.Vex.Padd
import KrakenRefinement.Sim.Forms.Sse.Arith

/-!
# Stage U2: VEX `vpsrld` by an immediate, over `xstepM`

`vpsrld dst, src, imm` with two xmm registers (`VEX.128.66.0F.W0 72 /2 ib`) or two ymm registers
(`VEX.256`), under `Enc.encX`: the destination in VEX.vvvv, the source in ModRM.rm, `/2` in
ModRM.reg, the immediate byte last, behind a `C5` or `C4` prefix.
* the model fails on these bytes: `vex_0f_execute` reaches `x86_model_error` (`dispatch_vpsrld`);
* `decodeM` intercepts them as `.vpsrld` (`Manual/Decode.lean`), and `execM` writes
  `psrldImm KL src imm` (`Manual/Sdm.lean`) to the destination with bits 511:32·KL cleared;
* Kraken writes `mapLanes 32 (shift or 0)` of the source, zero-extended (`setAvx`), which is
  `psrldImm` by `psrld_eq` (`Manual/Agree.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse
open KrakenRefinement.Sim.Vex

namespace KrakenRefinement.Manual

/-! ## The forms -/

/-- VEX `vpsrld` by an immediate, two xmm or two ymm registers (any address size). -/
def VexPsrldRI (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm) (e : ConstExpr),
    i = .avx aw .W128 (.vpsrld (.avx (.xmm a)) (.avx (.xmm b)) e) ∨
    i = .avx aw .W256 (.vpsrld (.avx (.ymm a)) (.avx (.ymm b)) e)

/-! ## Encoding -/

/-- The bytes of `vpsrld a, b, e` at one VEX width. -/
theorem encX_vpsrld {w : AvxWidth} {l : Bool} (hl : Enc.vexL w = some l) (hw : w ≠ .W512)
    (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b : RegMm) (e : ConstExpr)
    (bs : List UInt8)
    (he : Enc.encX.encode L c (.avx aw w (.vpsrld (.avx (ctor a)) (.avx (ctor b)) e)) = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧
      bs = Enc.vexPrefix c.hint.2.vex3 false false (decide (8 ≤ Enc.mmNum b)) 1 false
        (Enc.mmNum a) l 1 ++ [0x72, Enc.modrm 3 2 (Enc.mmNum b)] ++
        Enc.leBytes (Narrow.immV L c.addr bs e) 1 := by
  have he' := encX_avx he
  cases ha : Enc.vecNum (ctor a) with
  | none =>
    cases w <;> simp_all [Enc.avxForms, Enc.u2Forms]
  | some na =>
    cases hb : Enc.vecNum (ctor b) with
    | none => cases w <;> simp_all [Enc.avxForms, Enc.u2Forms]
    | some nb =>
      obtain ⟨rfl, ha'⟩ := hnum a na ha
      obtain ⟨rfl, hb'⟩ := hnum b nb hb
      refine ⟨ha', hb', ?_⟩
      have hf : Enc.avxForms aw c.hint (.vpsrld (.avx (ctor a)) (.avx (ctor b)) e) =
          some (Enc.vexForms c.hint.2 1 false (Enc.mmNum a) l 1 0x72 2 (Enc.vecMod (Enc.mmNum b))
            [[Enc.imm8 e]]) := by
        cases w with
        | W512 => exact absurd rfl hw
        | _ => simp [Enc.avxForms, Enc.u2Forms, ha, hb, hl]
      rw [hf] at he'
      simp only [Option.bind_eq_bind, Option.bind_some] at he'
      obtain ⟨cand, hc, hres⟩ := firstFit_mem he'
      simp only [Enc.vexForms, Enc.vecMod, List.flatMap_cons, List.flatMap_nil, List.map_cons,
        List.map_nil, List.append_nil, List.mem_singleton, List.nil_append] at hc
      subst hc
      rw [show Enc.lits (Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ 2)) false
            (decide (8 ≤ Enc.mmNum b)) 1 false (Enc.mmNum a) l 1 ++ [0x72]) ++
            [Enc.Piece.lit (Enc.modrm 3 2 (Enc.mmNum b))] ++ [Enc.imm8 e] =
          Enc.lits (Enc.vexPrefix c.hint.2.vex3 false false (decide (8 ≤ Enc.mmNum b)) 1 false
            (Enc.mmNum a) l 1 ++ [0x72, Enc.modrm 3 2 (Enc.mmNum b)]) ++ [Enc.imm8 e] by
          simp [Enc.lits]] at hres
      simpa using (Narrow.resolve_imm hres).1

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (a b : RegMm) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem vpsrldX_instrEffect :
    (instrEffect k (.avx aw .W128 (.vpsrld (.avx (.xmm a)) (.avx (.xmm b)) e)) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a ((psrldImm 4 ((dat.zmms.get512 b).extractLsb' 0 (32 * 4))
          (immByte k e)).setWidth 512) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have h := psrld_eq 4 ((dat.zmms.get512 b).extractLsb' 0 (32 * 4)) (immByte k e)
  rw [← h, ← take_eq_extractLsb']
  exact Iff.rfl

theorem vpsrldY_instrEffect :
    (instrEffect k (.avx aw .W256 (.vpsrld (.avx (.ymm a)) (.avx (.ymm b)) e)) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a ((psrldImm 8 ((dat.zmms.get512 b).extractLsb' 0 (32 * 8))
          (immByte k e)).setWidth 512) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  have h := psrld_eq 8 ((dat.zmms.get512 b).extractLsb' 0 (32 * 8)) (immByte k e)
  rw [← h, ← take_eq_extractLsb']
  exact Iff.rfl

end Kraken

/-! ## Model side: the model has no semantics for these bytes -/

variable [SailChoice]

theorem dispatch_vpsrld (pm sr tr pf rex vp modrm sib) {d : VexDec} (hd : d.Holds vp)
    (hpp : d.pp = 1#2) (hreg : _get_modr_m_reg modrm = 2#3) (σ : XState) :
    ∃ e σ', (vex_0f_execute pm sr tr pf rex vp 0x72#8 modrm sib).run σ = .error e σ' := by
  rcases l_cases d.l with hl | hl <;>
  simp +decide only [vex_0f_execute, ext_vex_0f_execute, Bool.false_eq_true, ↓reduceIte, hd.pp,
    hd.l, hpp, hl, pure_bind, hreg] <;>
  exact run_model_error _ _ σ

/-! ## One width -/

/-- A decoded VEX instruction with register numbers `reg`, `rm`, `vvvv`. -/
def vexD (op : MOp) (KL reg rm vvvv : Nat) (imm : BitVec 8) (len : Nat) : MDec :=
  { op, enc := .vex, KL, reg := BitVec.ofNat 5 reg, rm := BitVec.ofNat 5 rm,
    vvvv := BitVec.ofNat 5 vvvv, imm, len }

omit [SailChoice] in
/-- The simulation of VEX `vpsrld` by an immediate at `KL` dwords (VEX.L = `l`), given its bytes
(`henc`) and Kraken's effect (`heff`). -/
theorem instrSimM_vpsrldRow (I : Width → RegMm → RegMm → ConstExpr → Instr) (KL : Nat) (l : Bool)
    (hKL : l = false ∧ KL = 4 ∨ l = true ∧ KL = 8)
    (henc : ∀ (L : Labels) (c : EncCtx Enc.encX.Hint) aw a b e bs,
      Enc.encX.encode L c (I aw a b e) = some bs →
      Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧
      bs = Enc.vexPrefix c.hint.2.vex3 false false (decide (8 ≤ Enc.mmNum b)) 1 false
        (Enc.mmNum a) l 1 ++ [0x72, Enc.modrm 3 2 (Enc.mmNum b)] ++
        Enc.leBytes (Narrow.immV L c.addr bs e) 1)
    (heff : ∀ [Host] (k : Nat) aw a b e (dat : MachineData) (P : MachineState → Prop),
      (instrEffect k (I aw a b e) dat).All P ↔
      P ⟨{ dat with zmms := dat.zmms.set512 a ((psrldImm KL
          ((dat.zmms.get512 b).extractLsb' 0 (32 * KL)) (immByte k e)).setWidth 512) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) :
    InstrSimForM Enc.encX (fun i => ∃ aw a b e, i = I aw a b e) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hb, hbs'⟩ := henc _ _ aw a b e bs hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hbs'
  rw [heff] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  obtain ⟨H, hH⟩ : ∃ H, H = Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 false false
      (decide (8 ≤ Enc.mmNum b)) 1 false (Enc.mmNum a) l 1 ++
      [0x72, Enc.modrm 3 2 (Enc.mmNum b)] := ⟨_, rfl⟩
  have hbsH : bs = H ++ Enc.leBytes v 1 := by rw [hH]; exact hbs'
  have hHl : H.length ≤ 5 := by rw [hH, vexPrefix_eq]; split <;> simp
  have hbl : bs.length = H.length + 1 := by rw [hbsH]; simp [Enc.leBytes]
  have hbH : ∀ j (hj : j < H.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (H[j]).toBitVec := fun j hj => by
    rw [hbytes j (by omega)]; congr 2; simp only [hbsH]; exact List.getElem_append_left hj
  -- the model fails
  obtain ⟨hmd3, hregf, -⟩ := modrm_fields_any 3 2 (Enc.mmNum b) (by decide)
  obtain ⟨pf, vp, dc, -, -, -, hd, hdo, hfde⟩ := decode_vex hR.mode hR.pc.1 (.inl rfl) ha
    (by decide) hH hbH (fun j hj => hcan j (by omega)) (by rw [hmd3]) (by decide)
  have hx : xstep σ = none := by
    obtain ⟨e', σ', h'⟩ := dispatch_vpsrld .Mode_64bit (s.pc.toBitVec.setWidth 48)
      ((s.pc.toBitVec + BitVec.ofNat 64 H.length).setWidth 48) pf 0#8 vp
      (Enc.modrm 3 2 (Enc.mmNum b)).toBitVec 0#8 hd (by rw [hdo.pp]) (by rw [hregf]) σ
    rw [ite_eq_left_of_eq_true _ _ (eq_self 1), show (0x72 : UInt8).toBitVec = 0x72#8 from rfl]
      at hfde
    exact xstep_none_of_error (hfde.trans h')
  -- the manual semantics intercepts the bytes
  obtain ⟨P, hP, hPl, hdec⟩ := decodeM_vex (b := codeByteM σ s.pc.toBitVec) (bs := bs) ha
    (by decide) hbs' (codeByteM_eq hbytes hcan)
  have hlb : (Enc.leBytes v 1).length = 1 := by simp [Enc.leBytes]
  rw [hlb] at hPl
  have hcb := codeByteM_eq hbytes hcan
  have hpre : (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 false false
      (decide (8 ≤ Enc.mmNum b)) 1 false (Enc.mmNum a) l 1).length = P := by
    have := congrArg List.length hbs'; simp at this; omega
  have b0 : codeByteM σ s.pc.toBitVec P = some (0x72 : UInt8).toBitVec := by
    rw [hcb P (by omega)]; congr 2; simp only [hbs']
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp [hpre]
  have b1 : codeByteM σ s.pc.toBitVec (P + 1) = some (Enc.modrm 3 2 (Enc.mmNum b)).toBitVec := by
    rw [hcb (P + 1) (by omega)]; congr 2; simp only [hbs']
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp [hpre]
  have b2 : codeByteM σ s.pc.toBitVec (P + 2) = some (BitVec.ofInt 8 v) := by
    rw [hcb (P + 2) (by omega), ← leBytes_one]; congr 2
    simp only [hbs']
    rw [List.getElem_append_right (by simp; omega)]
    simp [hpre, Enc.leBytes]
  obtain ⟨m1, m2, -, m4⟩ := modrm_dec 2 (Enc.mmNum b) (by decide) hb
  have hdm : decodeM (codeByteM σ s.pc.toBitVec) = some (vexD .vpsrld KL 2 (Enc.mmNum b) (Enc.mmNum a) (BitVec.ofInt 8 v) (P + 3)) := by
    rw [hdec]
    simp only [vexD, decodeVexBody, b0, b1, b2, Option.bind_eq_bind, Option.bind_some, m1, m2, m4,
      vvvv_dec _ ha]
    rcases hKL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp +decide [guard]
  have hi := interceptM_eq hR.mode hR.pc.1 hdm (by simp only [vexD]; omega)
    (by simp only [vexD]; rw [show P + 3 = bs.length by omega]; exact hcan _ (Nat.le_refl _))
  -- the manual step
  have himm : BitVec.ofInt 8 v = immByte k e := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  have hrun := execM_run_vec hR.mode hR.regs.2 s.pc.toBitVec
    (vexD .vpsrld KL 2 (Enc.mmNum b) (Enc.mmNum a) (BitVec.ofInt 8 v) (P + 3))
    (fun _ => ⟨by simp [vexD], by simp [vexD]⟩)
  have hvr : vecResult (vexD .vpsrld KL 2 (Enc.mmNum b) (Enc.mmNum a) (BitVec.ofInt 8 v) (P + 3))
      (zmmVec s.data.zmms) = zmmVec (s.data.zmms.set512 a ((psrldImm KL
        ((s.data.zmms.get512 b).extractLsb' 0 (32 * KL)) (immByte k e)).setWidth 512)) := by
    simp only [vexD, vecResult, zmmAt_zmmVec, setZero_zmmVec, himm]
  rw [hvr] at hrun
  exact sim_zmm_ripM hR (xstepM_manual hx hi hrun) hQ rfl rfl rfl rfl rfl
    (by simp only [vexD]; rw [show P + 3 = bs.length by omega, hlen, hpc]; simp) hC.1

/-! ## The two widths -/

omit [SailChoice] in
theorem instrSimM_vpsrldX : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.vpsrld (.avx (.xmm a)) (.avx (.xmm b)) e)) :=
  instrSimM_vpsrldRow _ 4 false (.inl ⟨rfl, rfl⟩)
    (encX_vpsrld rfl (by decide) AvxReg.xmm (fun _ _ => vecNum_xmm))
    (fun k aw a b e dat P => vpsrldX_instrEffect k aw a b e dat P)

omit [SailChoice] in
theorem instrSimM_vpsrldY : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm)
    (e : ConstExpr), i = .avx aw .W256 (.vpsrld (.avx (.ymm a)) (.avx (.ymm b)) e)) :=
  instrSimM_vpsrldRow _ 8 true (.inr ⟨rfl, rfl⟩)
    (encX_vpsrld rfl (by decide) AvxReg.ymm (fun _ _ => vecNum_ymm))
    (fun k aw a b e dat P => vpsrldY_instrEffect k aw a b e dat P)

omit [SailChoice] in
/-- VEX `vpsrld` by an immediate, xmm and ymm. -/
theorem instrSimM_vexPsrldRI : InstrSimForM Enc.encX VexPsrldRI := by
  refine instrSimM_mono (fun i hi => ?_) (instrSimM_or instrSimM_vpsrldX instrSimM_vpsrldY)
  obtain ⟨aw, a, b, e, h | h⟩ := hi
  · exact .inl ⟨aw, a, b, e, h⟩
  · exact .inr ⟨aw, a, b, e, h⟩

end KrakenRefinement.Manual
