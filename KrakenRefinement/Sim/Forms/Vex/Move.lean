import KrakenRefinement.Sim.Forms.Vex.Decode
import KrakenRefinement.Sim.Forms.Sse.Move
import KrakenRefinement.Model.Forms.Vex.Move

/-!
# C-1 `vmovups`/`vmovdqu` between registers (EXTEND-ABC §1.5)

`vmovups` and `vmovdqu` with a register destination and a register source, at xmm (VEX.L = 0)
and ymm (VEX.L = 1), under `Enc.encX`: the encoder emits the load opcode (`10`, `6F`) with the
destination in ModRM.reg or, with the hint's `swap`, the store opcode (`11`, `7F`) with the
destination in ModRM.rm, behind a `C5` or (`vex3`, or a source/destination register above 7 in
ModRM.rm) `C4` prefix. Kraken (`setAvx`) and the model (register types 2/3) both write the
source's low 128/256 bits and clear the destination's bits above.

`instrSim_vmovRow` is the proof for one mnemonic at one width; `instrSim_vexMovRR` is the four
together, for the predicate `VexMovRR`. The ymm *stores* to memory are not register forms and
are not here (I-7).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.Vex

/-! ## The forms -/

/-- `vmovups` or `vmovdqu` between xmm registers or between ymm registers (any address size). -/
def VexMovRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.vmovups (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W128 (.vmovdqu (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W256 (.vmovups (.avx (.ymm a)) (.avx (.ymm b))) ∨
    i = .avx aw .W256 (.vmovdqu (.avx (.ymm a)) (.avx (.ymm b)))

/-! ## Encoding -/

theorem enc_vexForms_rr {L : Labels} {ad : Int64} {vh : Enc.VexHint} {map : Nat} {W : Bool}
    {vvvv : Nat} {l : Bool} {pp : Nat} {opc : UInt8} {reg n : Nat} {bs : List UInt8}
    (he : some (Enc.vexForms vh map W vvvv l pp opc reg (Enc.vecMod n)) >>= Enc.firstFit L ad =
      some bs) :
    bs = Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) false (decide (8 ≤ n)) map W vvvv l pp ++
      [opc, Enc.modrm 3 reg n] := by
  simp only [Option.bind_eq_bind, Option.bind_some, Enc.vexForms, Enc.vecMod] at he
  obtain ⟨c, hc, hres⟩ := firstFit_mem he
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.mem_singleton] at hc
  subst hc
  rw [resolve_eq, show Enc.lits ([] ++ Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) false
      (decide (8 ≤ n)) map W vvvv l pp ++ [opc]) ++ [Enc.Piece.lit (Enc.modrm 3 reg n)] =
      Enc.lits (Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) false (decide (8 ≤ n)) map W vvvv l pp ++
        [opc, Enc.modrm 3 reg n]) by simp [Enc.lits], mapM_lits] at hres
  simp only [Option.map_some, Option.some.injEq] at hres
  rw [← hres, flatten_map_singleton]

theorem vecNum_ymm {r : RegMm} {n : Nat} (h : Enc.vecNum (.ymm r) = some n) :
    n = Enc.mmNum r ∧ n < 16 := by
  simp only [Enc.vecNum] at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

/-- The bytes of a VEX move between registers `ra` (destination) and `rb`, given their numbers. -/
theorem enc_vexMove {L : Labels} {ad : Int64} {pp : Nat} {ld st : UInt8} {w : AvxWidth}
    {aw : Width} {h : Enc.HintX} {ra rb : AvxReg w} {l : Bool} (hl : Enc.vexL w = some l)
    {na nb : Nat} (ha : Enc.vecNum ra = some na) (hb : Enc.vecNum rb = some nb)
    {bs : List UInt8}
    (he : Enc.vexMove pp ld st aw h (.avx ra) (.avx rb) >>= Enc.firstFit L ad = some bs) :
    ∃ opc reg n, ((opc = ld ∧ reg = na ∧ n = nb) ∨ (opc = st ∧ reg = nb ∧ n = na)) ∧
      bs = Enc.vexPrefix h.2.vex3 (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n] := by
  simp only [Enc.vexMove, hl, ha, hb, Option.bind_eq_bind, Option.bind_some] at he
  cases hs : h.1.swap
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at he
    exact ⟨_, _, _, .inl ⟨rfl, rfl, rfl⟩, enc_vexForms_rr he⟩
  · simp only [hs, ↓reduceIte] at he
    exact ⟨_, _, _, .inr ⟨rfl, rfl, rfl⟩, enc_vexForms_rr he⟩

/-! ## Model-side facts -/

theorem vbit_not_beq (c : Bool) : (vbit (!c) == 0#1) = c := by cases c <;> rfl

/-- The register numbers the model computes from the decoded prefix and ModRM. -/
theorem vex_regIdx {d : VexDec} {r b : Bool} (hr : d.r = vbit (!r)) (hb : d.b = vbit (!b))
    {reg n : Nat} (hreg : reg < 16) (hn : n < 16) (hR : r = decide (8 ≤ reg))
    (hB : b = decide (8 ≤ n)) :
    reg_index (BitVec.ofNat 3 reg) (bits_of_int d.rex 8) 2#2 = BitVec.ofNat 4 reg ∧
    reg_index (BitVec.ofNat 3 n) (bits_of_int d.rex 8) 0#2 = BitVec.ofNat 4 n := by
  obtain ⟨-, h2, -, h0⟩ := rex_bits d
  refine ⟨regIdx_vec reg hreg ?_, regIdx_vec n hn ?_⟩
  · rw [show BitVec.toNatInt (2#2) = 2 from rfl, h2, hr, vbit_not_beq, hR]
  · rw [show BitVec.toNatInt (0#2) = 0 from rfl, h0, hb, vbit_not_beq, hB]

theorem lBits_bit (l : Bool) (B : Nat) (hB : l = false ∧ B = 128 ∨ l = true ∧ B = 256) :
    lBits (vbit l) = B := by
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem vecMove_zmmVec [SailChoice] (σ : XState) (z : RegZmms) (a b : RegMm)
    (ha : Enc.mmNum a < 16) (hb : Enc.mmNum b < 16) (B : Nat) (x : BitVec 64) :
    vecMove σ (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) (BitVec.ofNat 4 (Enc.mmNum b)) B x =
      { σ with regs := (σ.regs.insert .zmms (zmmVec (z.set512 a
        (((z.get512 b).take B).zeroExtend 512)))).insert .rip x } := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  have eb : (BitVec.ofNat 4 (Enc.mmNum b)).toNat = mmIdx b := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [vecMove, zmmVec_set512, ← getElem_zmmVec, take_eq_setWidth, ea, eb,
    Sail.BitVec.zeroExtend]

/-! ## One row: a mnemonic at one width, with its load and store opcode -/

/-- The simulation for one family `I` of VEX moves between registers, at operand width `B`
(VEX.L = `l`), with pp and the load/store opcodes `ld`/`st`, given its bytes (`henc`) and
Kraken's effect (`heff`). -/
theorem instrSim_vmovRow (I : Width → RegMm → RegMm → Instr) (B : Nat) (l : Bool) (pp : Nat)
    (ld st : UInt8) (hB : l = false ∧ B = 128 ∨ l = true ∧ B = 256)
    (hop : ld = 0x10 ∧ st = 0x11 ∧ pp = 0 ∨ ld = 0x6F ∧ st = 0x7F ∧ pp = 2)
    (henc : ∀ (L : Labels) (c : EncCtx Enc.encX.Hint) aw a b bs,
      Enc.encX.encode L c (I aw a b) = some bs → Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧
      ∃ opc reg n, ((opc = ld ∧ reg = Enc.mmNum a ∧ n = Enc.mmNum b) ∨
        (opc = st ∧ reg = Enc.mmNum b ∧ n = Enc.mmNum a)) ∧
      bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n])
    (heff : ∀ [Host] (k : Nat) aw a b (dat : MachineData) (P : MachineState → Prop),
      (instrEffect k (I aw a b) dat).All P ↔
      P ⟨{ dat with zmms := dat.zmms.set512 a (((dat.zmms.get512 b).take B).zeroExtend 512) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) :
    InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm), i = I aw a b) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hb, opc, reg, n, hsel, rfl⟩ := henc _ _ aw a b bs hbs
  rw [heff, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  have hreg16 : reg < 16 := by rcases hsel with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> assumption
  have hn16 : n < 16 := by rcases hsel with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> assumption
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 reg n (by decide)
  have hpp4 : pp < 4 := by rcases hop with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hop77 : opc.toBitVec ≠ 0x77#8 := by
    rcases hsel with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hop with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      decide
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hfde⟩ := decode_vex hm hrip (.inl rfl)
    (by decide) hpp4 rfl hbytes hcan (by rw [hmd3]) hop77
  obtain ⟨iR, iB⟩ := vex_regIdx hdo.r hdo.b hreg16 hn16 rfl rfl
  have hL : (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 (decide (8 ≤ reg)) false
      (decide (8 ≤ n)) 1 false 0 l pp ++ [opc, Enc.modrm 3 reg n]).length ≤ 15 := by
    rw [vexPrefix_eq]; split <;> simp
  have hdisp := dispatch_vmov .Mode_64bit (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3
      (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n]).length).setWidth 48) pf 0#8 vp
    (Enc.modrm 3 reg n).toBitVec 0#8 hd hdo.vvvv opc.toBitVec (BitVec.ofNat 2 pp) (by
      rcases hsel with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hop with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp) hdo.pp
  obtain ⟨z', hz'⟩ : ∃ z', z' = s.data.zmms.set512 a
      (((s.data.zmms.get512 b).take B).zeroExtend 512) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s.pc.toBitVec + BitVec.ofNat 64
      (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3
      (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n]).length := ⟨_, rfl⟩
  have hpost : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (σ.regs.insert .zmms (zmmVec z')).insert .rip x } := by
    rw [hfde, ite_eq_left_of_eq_true _ _ (eq_self 1), hdisp, run_bind,
      Model.Sse.chk_exc_legacy_run hm _ (by decide) _ hlck]
    simp only
    rw [hz', hx, ← vecMove_zmmVec σ _ a b ha hb, ← lBits_bit l B hB, ← hdo.l]
    rcases hsel with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_left_of_eq_true _ _
          (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp),
        vmov_a_rr_run hm _ hL hcan hadr hseg hd (by rw [hmd3]) hz, hregf, hrmf, iR, iB]
    · rw [ite_eq_right_of_eq_false _ _
          (by rcases hop with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide),
        vmov_b_rr_run hm _ hL hcan hadr hseg hd (by rw [hmd3]) hz, hregf, hrmf, iR, iB]
  exact sim_zmm_rip hR hpost hQ rfl hz'.symm rfl rfl rfl (by
    rw [hx, hpc]
    generalize (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 (decide (8 ≤ reg)) false
      (decide (8 ≤ n)) 1 false 0 l pp ++ [opc, Enc.modrm 3 reg n]).length = L
    simp) hC.1

/-- Kraken's effect of `vmovdqu ymm a, ymm b`: `b`'s low 256 bits, zero-extended, into `a`. -/
theorem vmovdquY_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W256 (.vmovdqu (.avx (.ymm a)) (.avx (.ymm b)))) dat).All P ↔
      P ⟨{ dat with zmms := dat.zmms.set512 a (((dat.zmms.get512 b).take 256).zeroExtend 512) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

/-! ## The four rows -/

/-- The bytes of a VEX move between registers of one width (`vmovups` or `vmovdqu`). -/
theorem encX_vmov {w : AvxWidth} {l : Bool} (hl : Enc.vexL w = some l) (pp : Nat) (ld st : UInt8)
    (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    (mk : AvxRegOrMem w → AvxRegOrMem w → AvxOperation w)
    (hmk : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b : RegMm) (bs : List UInt8)
    (he : Enc.encX.encode L c (.avx aw w (mk (.avx (ctor a)) (.avx (ctor b)))) = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧
      ∃ opc reg n, ((opc = ld ∧ reg = Enc.mmNum a ∧ n = Enc.mmNum b) ∨
        (opc = st ∧ reg = Enc.mmNum b ∧ n = Enc.mmNum a)) ∧
      bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n] := by
  have he' := encX_avx he
  erw [hmk] at he'
  cases ha : Enc.vecNum (ctor a) with
  | none => simp [Enc.vexMove, hl, ha] at he'
  | some na =>
    cases hb : Enc.vecNum (ctor b) with
    | none => simp [Enc.vexMove, hl, ha, hb] at he'
    | some nb =>
      obtain ⟨rfl, ha'⟩ := hnum a na ha
      obtain ⟨rfl, hb'⟩ := hnum b nb hb
      exact ⟨ha', hb', enc_vexMove hl ha hb he'⟩

theorem instrSim_vmovupsX : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.vmovups (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSim_vmovRow _ 128 false 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩)
    (encX_vmov rfl 0 0x10 0x11 AvxReg.xmm (fun _ _ => vecNum_xmm) _
      (fun _ _ _ _ => rfl))
    (fun _ _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquX : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.vmovdqu (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSim_vmovRow _ 128 false 2 0x6F 0x7F (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl, rfl⟩)
    (encX_vmov rfl 2 0x6F 0x7F AvxReg.xmm (fun _ _ => vecNum_xmm) _
      (fun _ _ _ _ => rfl))
    (fun _ _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovupsY : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W256 (.vmovups (.avx (.ymm a)) (.avx (.ymm b)))) :=
  instrSim_vmovRow _ 256 true 0 0x10 0x11 (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩)
    (encX_vmov rfl 0 0x10 0x11 AvxReg.ymm (fun _ _ => vecNum_ymm) _
      (fun _ _ _ _ => rfl))
    (fun _ _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdquY : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W256 (.vmovdqu (.avx (.ymm a)) (.avx (.ymm b)))) :=
  instrSim_vmovRow _ 256 true 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl, rfl⟩)
    (encX_vmov rfl 2 0x6F 0x7F AvxReg.ymm (fun _ _ => vecNum_ymm) _
      (fun _ _ _ _ => rfl))
    vmovdquY_instrEffect

/-- `vmovups`/`vmovdqu` between xmm or ymm registers. -/
theorem instrSim_vexMovRR : InstrSimFor Enc.encX VexMovRR := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsX (instrSim_or
    instrSim_vmovdquX (instrSim_or instrSim_vmovupsY instrSim_vmovdquY)))
  obtain ⟨aw, a, b, h | h | h | h⟩ := hi
  · exact .inl ⟨aw, a, b, h⟩
  · exact .inr (.inl ⟨aw, a, b, h⟩)
  · exact .inr (.inr (.inl ⟨aw, a, b, h⟩))
  · exact .inr (.inr (.inr ⟨aw, a, b, h⟩))

end KrakenRefinement.Sim.Vex
