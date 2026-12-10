import KrakenRefinement.Manual.Sim.Legacy
import KrakenRefinement.Manual.Sim.EvexDispatch
import KrakenRefinement.Manual.Sim.EvexDecode

/-!
# Stage U2: the EVEX forms over `xstepM`

`vmovdqu32`, `vmovdqa32` (register to register, `6F` or, with the encoder's `swap` hint, `7F`),
`vprord` by an immediate and `vpternlogd` at 128, 256 and 512 bits, and `vpsrld` by an immediate
at 512 bits, every register 0-31, under `Enc.encX`, which emits `Enc.evexRR` (no masking, no
broadcast, W0).
* the model fails on every EVEX instruction (`xstep_none_evex`, `Manual/Sim/EvexDispatch.lean`);
* `decodeM` intercepts the bytes (field lemmas of `Manual/Sim/EvexDecode.lean`), and `execM`
  writes the SDM result (`Manual/Sdm.lean`, `Manual/Exec.lean`) with bits 511:32·KL cleared;
* Kraken's `setAvx` writes its result zero-extended; its operations are the SDM's by
  `Manual/Agree.lean`.
Each form gives a byte specification (`EvexSpec`: what `decodeM` returns on the encoder's bytes and
what `vecResult` computes); `instrSimM_evexRow` turns a specification and Kraken's effect into the
simulation.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Manual

/-! ## The row: a byte specification and Kraken's effect give the simulation -/

/-- What the manual semantics does on the bytes `bs`: `decodeM` returns `d` (a vector-register
form of length `bs.length ≤ 15` starting with `62`), whose result writes `v` to register `r`. -/
def EvexSpec (bs : List UInt8) (r : RegMm) (v : RegZmms → BitVec 512) : Prop :=
  ∃ d : MDec, d.len = bs.length ∧ 2 ≤ bs.length ∧ bs.length ≤ 15 ∧ bs[0]? = some 0x62 ∧
    (∀ b : Nat → Option (BitVec 8), (∀ j (hj : j < bs.length), b j = some (bs[j]).toBitVec) →
      decodeM b = some d) ∧
    (∀ w, d.op ≠ .vmovToXmm w ∧ d.op ≠ .vmovFromXmm w) ∧
    ∀ z, vecResult d (zmmVec z) = zmmVec (z.set512 r (v z))

/-- The simulation of an EVEX form over `xstepM`: the destination `D`, the value `V` (of the
register file and the immediate byte), the byte specification and Kraken's effect. -/
theorem instrSimM_evexRow (I : Width → RegMm → RegMm → RegMm → ConstExpr → Instr)
    (D : RegMm → RegMm → RegMm → RegMm)
    (V : RegZmms → RegMm → RegMm → RegMm → BitVec 8 → BitVec 512)
    (hspec : ∀ (L : Labels) (c : EncCtx Enc.encX.Hint) aw a b x e bs,
      Enc.encX.encode L c (I aw a b x e) = some bs →
      EvexSpec bs (D a b x) (fun z => V z a b x (BitVec.ofInt 8 (Narrow.immV L c.addr bs e))))
    (heff : ∀ [Host] (k : Nat) aw a b x e (dat : MachineData) (P : MachineState → Prop),
      (instrEffect k (I aw a b x e) dat).All P ↔
      P ⟨{ dat with zmms := dat.zmms.set512 (D a b x) (V dat.zmms a b x (immByte k e)) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) :
    InstrSimForM Enc.encX (fun i => ∃ aw a b x e, i = I aw a b x e) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, x, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨d, hdl, hl2, hl15, hb0, hdec, hop, hvr⟩ := hspec _ _ aw a b x e bs hbs
  rw [heff] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  -- the model fails
  have hx : xstep σ = none := by
    refine xstep_none_evex hR.mode hR.pc.1 (fun j hj => hcan j (by omega)) ?_ (hbytes 1 (by omega))
    have := hbytes 0 (by omega)
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb0
    simpa [hb0] using this
  -- the manual semantics intercepts the bytes
  have hi := interceptM_eq hR.mode hR.pc.1 (hdec _ (codeByteM_eq hbytes hcan)) (by omega)
    (by rw [hdl]; exact hcan _ (Nat.le_refl _))
  -- the manual step
  have himm : BitVec.ofInt 8 (Narrow.immV inferInstance (ctxAt Enc.encX hints k).addr bs e) =
      immByte k e := by
    rw [Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  have hrun := execM_run_vec hR.mode hR.regs.2 s.pc.toBitVec d hop
  rw [hvr, himm] at hrun
  exact sim_zmm_ripM hR (xstepM_manual hx hi hrun) hQ rfl rfl rfl rfl rfl
    (by rw [hdl, hlen, hpc]; simp) hC.1

/-! ## Encoding -/

theorem encX_lits {L : Labels} {c : EncCtx Enc.encX.Hint} {aw : Width} {w : AvxWidth}
    {op : AvxOperation w} {H : List UInt8} (hf : Enc.avxForms aw c.hint op = some [Enc.lits H])
    {bs : List UInt8} (he : Enc.encX.encode L c (.avx aw w op) = some bs) : bs = H := by
  have he' := encX_avx he
  rw [hf] at he'
  simp only [Option.bind_eq_bind, Option.bind_some] at he'
  obtain ⟨cand, hc, hres⟩ := firstFit_mem he'
  simp only [List.mem_singleton] at hc
  subst hc
  rw [resolve_eq, mapM_lits] at hres
  simp only [Option.map_some, Option.some.injEq] at hres
  rw [← hres, flatten_map_singleton]

theorem encX_lits_imm {L : Labels} {c : EncCtx Enc.encX.Hint} {aw : Width} {w : AvxWidth}
    {op : AvxOperation w} {H : List UInt8} {e : ConstExpr}
    (hf : Enc.avxForms aw c.hint op = some [Enc.lits H ++ [Enc.imm8 e]])
    {bs : List UInt8} (he : Enc.encX.encode L c (.avx aw w op) = some bs) :
    bs = H ++ Enc.leBytes (Narrow.immV L c.addr bs e) 1 := by
  have he' := encX_avx he
  rw [hf] at he'
  simp only [Option.bind_eq_bind, Option.bind_some] at he'
  obtain ⟨cand, hc, hres⟩ := firstFit_mem he'
  simp only [List.mem_singleton] at hc
  subst hc
  exact (Narrow.resolve_imm hres).1

/-! ## Decoding -/

/-- The bytes `decodeEvex` reads, on `Enc.evexRR … ++ tail`. -/
theorem evex_bytes {b : Nat → Option (BitVec 8)} {map pp LL : Nat} {opc : UInt8}
    {reg rm vvvv : Nat} {tail bs : List UInt8}
    (hbs : bs = Enc.evexRR map pp LL opc reg rm vvvv ++ tail)
    (hb : ∀ j (hj : j < bs.length), b j = some (bs[j]).toBitVec) :
    b 0 = some 0x62#8 ∧ b 1 = some (evP0 reg rm map).toBitVec ∧
    b 2 = some (evP1 vvvv pp).toBitVec ∧ b 3 = some (evP2 LL vvvv).toBitVec ∧
    b 4 = some opc.toBitVec ∧ b 5 = some (Enc.modrm 3 reg rm).toBitVec ∧
    ∀ t, tail = [t] → b 6 = some t.toBitVec := by
  subst hbs
  rw [evexRR_eq] at hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · simpa using hb 0 (by simp)
  · simpa using hb 1 (by simp)
  · simpa using hb 2 (by simp)
  · simpa using hb 3 (by simp)
  · simpa using hb 4 (by simp)
  · simpa using hb 5 (by simp)
  · subst ht; simpa using hb 6 (by simp)

/-- A decoded EVEX instruction with register numbers `reg`, `rm`, `vvvv`. -/
def evexD (op : MOp) (KL reg rm vvvv : Nat) (imm : BitVec 8) (len : Nat) : MDec :=
  { op, enc := .evex, KL, reg := BitVec.ofNat 5 reg, rm := BitVec.ofNat 5 rm,
    vvvv := BitVec.ofNat 5 vvvv, imm, len }

theorem mmNum_lt (a : RegMm) : Enc.mmNum a < 32 := by cases a <;> decide

/-- `decodeM` on `Enc.evexRR map pp LL opc reg rm vvvv ++ tail`, for the five opcode/map/pp
combinations of stage U2 (`hform`), every register below 32 and `L'L` below 3. -/
theorem decodeM_evexRR {b : Nat → Option (BitVec 8)} {map pp LL : Nat} {opc : UInt8}
    {reg rm vvvv : Nat} {tail bs : List UInt8} (hr : reg < 32) (hm : rm < 32) (hv : vvvv < 32)
    (hl : LL < 3) {op : MOp} {nimm : Nat}
    (hform : (map = 1 ∧ pp = 2 ∧ opc = 0x6F ∧ vvvv = 0 ∧ op = .vmovdqu32 false ∧ nimm = 0) ∨
      (map = 1 ∧ pp = 2 ∧ opc = 0x7F ∧ vvvv = 0 ∧ op = .vmovdqu32 true ∧ nimm = 0) ∨
      (map = 1 ∧ pp = 1 ∧ opc = 0x6F ∧ vvvv = 0 ∧ op = .vmovdqa32 false ∧ nimm = 0) ∨
      (map = 1 ∧ pp = 1 ∧ opc = 0x7F ∧ vvvv = 0 ∧ op = .vmovdqa32 true ∧ nimm = 0) ∨
      (map = 1 ∧ pp = 1 ∧ opc = 0x72 ∧ reg = 0 ∧ op = .vprord ∧ nimm = 1) ∨
      (map = 1 ∧ pp = 1 ∧ opc = 0x72 ∧ reg = 2 ∧ LL = 2 ∧ op = .vpsrld ∧ nimm = 1) ∨
      (map = 3 ∧ pp = 1 ∧ opc = 0x25 ∧ op = .vpternlogd ∧ nimm = 1))
    (htail : tail.length = nimm)
    (hbs : bs = Enc.evexRR map pp LL opc reg rm vvvv ++ tail)
    (hb : ∀ j (hj : j < bs.length), b j = some (bs[j]).toBitVec) :
    decodeM b = some (evexD op (4 * 2 ^ LL) reg rm vvvv (tail.headD 0).toBitVec bs.length) := by
  have hlen : bs.length = 6 + nimm := by rw [hbs, evexRR_eq]; simp [htail]; omega
  rw [hlen]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := evex_bytes hbs hb
  clear hb hbs hlen
  obtain ⟨m1, m2⟩ := modrm3_dec reg rm hr hm
  have hmap : map = 1 ∨ map = 3 := by
    rcases hform with h | h | h | h | h | h | h <;> simp [h.1]
  have hpp : pp < 4 := by rcases hform with h | h | h | h | h | h | h <;> simp [h.2.1]
  obtain ⟨p1, p2, p3, p4⟩ := evP0_dec reg rm map hr hm hmap
  obtain ⟨q1, q2, q3, q4⟩ := evP1_dec vvvv pp hv hpp
  obtain ⟨r1, r2, r3, r4, r5⟩ := evP2_dec LL vvvv hl hv
  rw [m2] at p3
  clear hmap hpp
  have hLL : LL = 0 ∨ LL = 1 ∨ LL = 2 := by omega
  rcases hform with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    rcases tail with _ | ⟨t, _ | ⟨t2, tl⟩⟩ <;> simp at htail <;>
    rcases hLL with hL | hL | hL <;> (first | subst hL | (exfalso; omega) | skip) <;>
    (try have h6 := h6 _ rfl
     simp +decide only [decodeM, decodeEvex, h0, h1, h2, h3, h4, h5, Option.bind_eq_bind,
       Option.bind_some, p1, p2, p3, p4, q1, q2, q3, q4, r1, r2, r3, r4, r5, m1, m2, h6, evexD,
       guard, ↓reduceIte] <;> simp +decide)

/-- A byte specification from the encoder's EVEX bytes and the manual result. -/
theorem evexSpec_of {map pp LL : Nat} {opc : UInt8} {reg rm vvvv : Nat} {tail bs : List UInt8}
    (hr : reg < 32) (hm : rm < 32) (hv : vvvv < 32) (hl : LL < 3) {op : MOp} {nimm : Nat}
    (hform : (map = 1 ∧ pp = 2 ∧ opc = 0x6F ∧ vvvv = 0 ∧ op = .vmovdqu32 false ∧ nimm = 0) ∨
      (map = 1 ∧ pp = 2 ∧ opc = 0x7F ∧ vvvv = 0 ∧ op = .vmovdqu32 true ∧ nimm = 0) ∨
      (map = 1 ∧ pp = 1 ∧ opc = 0x6F ∧ vvvv = 0 ∧ op = .vmovdqa32 false ∧ nimm = 0) ∨
      (map = 1 ∧ pp = 1 ∧ opc = 0x7F ∧ vvvv = 0 ∧ op = .vmovdqa32 true ∧ nimm = 0) ∨
      (map = 1 ∧ pp = 1 ∧ opc = 0x72 ∧ reg = 0 ∧ op = .vprord ∧ nimm = 1) ∨
      (map = 1 ∧ pp = 1 ∧ opc = 0x72 ∧ reg = 2 ∧ LL = 2 ∧ op = .vpsrld ∧ nimm = 1) ∨
      (map = 3 ∧ pp = 1 ∧ opc = 0x25 ∧ op = .vpternlogd ∧ nimm = 1))
    (htail : tail.length = nimm) (hbs : bs = Enc.evexRR map pp LL opc reg rm vvvv ++ tail)
    {r : RegMm} {v : RegZmms → BitVec 512}
    (hvr : ∀ z, vecResult (evexD op (4 * 2 ^ LL) reg rm vvvv (tail.headD 0).toBitVec bs.length)
      (zmmVec z) = zmmVec (z.set512 r (v z))) :
    EvexSpec bs r v := by
  have hnl : nimm ≤ 1 := by rcases hform with h | h | h | h | h | h | h <;> omega
  have hlen : bs.length = 6 + tail.length := by rw [hbs, evexRR_eq]; simp; omega
  refine ⟨_, rfl, by omega, by omega, by rw [hbs, evexRR_eq]; rfl,
    fun b hb => decodeM_evexRR hr hm hv hl hform htail hbs hb, fun w => ?_, hvr⟩
  rcases hform with ⟨-, -, -, -, rfl, -⟩ | ⟨-, -, -, -, rfl, -⟩ | ⟨-, -, -, -, rfl, -⟩ |
    ⟨-, -, -, -, rfl, -⟩ | ⟨-, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;>
    simp [evexD]

/-! ## `vprord` -/

/-- EVEX `vprord dst, src, imm` at 128, 256 or 512 bits (any address size). -/
def EvexProrRI (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm) (e : ConstExpr),
    i = .avx aw .W128 (.vprord (.avx (.xmm a)) (.avx (.xmm b)) e) ∨
    i = .avx aw .W256 (.vprord (.avx (.ymm a)) (.avx (.ymm b)) e) ∨
    i = .avx aw .W512 (.vprord (.avx (.zmm a)) (.avx (.zmm b)) e)

/-- The manual (and Kraken's) `vprord` result: the source's dwords rotated, zero-extended. -/
def prordV (LL : Nat) (z : RegZmms) (b : RegMm) (imm : BitVec 8) : BitVec 512 :=
  (prordImm (4 * 2 ^ LL) ((z.get512 b).extractLsb' 0 (32 * (4 * 2 ^ LL))) imm).setWidth 512

theorem spec_vprord {w : AvxWidth} (ctor : RegMm → AvxReg w) (LL : Nat) (hl : LL < 3)
    (hLL : Enc.evexLL w = LL) (hctor : ∀ r, Enc.vecNum32 (ctor r) = Enc.mmNum r)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b : RegMm) (e : ConstExpr)
    (bs : List UInt8)
    (he : Enc.encX.encode L c (.avx aw w (.vprord (.avx (ctor a)) (.avx (ctor b)) e)) = some bs) :
    EvexSpec bs a (fun z => prordV LL z b (BitVec.ofInt 8 (Narrow.immV L c.addr bs e))) := by
  have hbs := encX_lits_imm (e := e) (H := Enc.evexRR 1 1 LL 0x72 0 (Enc.mmNum b) (Enc.mmNum a))
    (by simp [Enc.avxForms, Enc.u2Forms, hctor, hLL]) he
  refine evexSpec_of (by decide) (mmNum_lt b) (mmNum_lt a) hl
    (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))))) (by simp [Enc.leBytes]) hbs
    fun z => ?_
  simp only [evexD, vecResult, zmmAt_zmmVec, setZero_zmmVec, headD_leBytes_one, prordV]

section Kraken
variable [Host] (k : Nat) (aw : Width) (a b : RegMm) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem vprordX_instrEffect :
    (instrEffect k (.avx aw .W128 (.vprord (.avx (.xmm a)) (.avx (.xmm b)) e)) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (prordV 0 dat.zmms b (immByte k e)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [prordV, ← prord_eq, ← take_eq_extractLsb']
  exact Iff.rfl

theorem vprordY_instrEffect :
    (instrEffect k (.avx aw .W256 (.vprord (.avx (.ymm a)) (.avx (.ymm b)) e)) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (prordV 1 dat.zmms b (immByte k e)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [prordV, ← prord_eq, ← take_eq_extractLsb']
  exact Iff.rfl

theorem vprordZ_instrEffect :
    (instrEffect k (.avx aw .W512 (.vprord (.avx (.zmm a)) (.avx (.zmm b)) e)) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (prordV 2 dat.zmms b (immByte k e)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [prordV, ← prord_eq, ← take_eq_extractLsb']
  exact Iff.rfl

end Kraken

set_option linter.unusedVariables false in
theorem instrSimM_vprordX : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.vprord (.avx (.xmm a)) (.avx (.xmm b)) e)) :=
  instrSimM_evexRow (fun aw a b _ e => .avx aw .W128 (.vprord (.avx (.xmm a)) (.avx (.xmm b)) e))
    (fun a _ _ => a) (fun z _ b _ imm => prordV 0 z b imm)
    (fun L c aw a b _ e bs h => spec_vprord AvxReg.xmm 0 (by decide) rfl (fun _ => rfl) L c aw a b e bs h)
    (fun k aw a b _ e dat P => vprordX_instrEffect k aw a b e dat P)

set_option linter.unusedVariables false in
theorem instrSimM_vprordY : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W256 (.vprord (.avx (.ymm a)) (.avx (.ymm b)) e)) :=
  instrSimM_evexRow (fun aw a b _ e => .avx aw .W256 (.vprord (.avx (.ymm a)) (.avx (.ymm b)) e))
    (fun a _ _ => a) (fun z _ b _ imm => prordV 1 z b imm)
    (fun L c aw a b _ e bs h => spec_vprord AvxReg.ymm 1 (by decide) rfl (fun _ => rfl) L c aw a b e bs h)
    (fun k aw a b _ e dat P => vprordY_instrEffect k aw a b e dat P)

set_option linter.unusedVariables false in
theorem instrSimM_vprordZ : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W512 (.vprord (.avx (.zmm a)) (.avx (.zmm b)) e)) :=
  instrSimM_evexRow (fun aw a b _ e => .avx aw .W512 (.vprord (.avx (.zmm a)) (.avx (.zmm b)) e))
    (fun a _ _ => a) (fun z _ b _ imm => prordV 2 z b imm)
    (fun L c aw a b _ e bs h => spec_vprord AvxReg.zmm 2 (by decide) rfl (fun _ => rfl) L c aw a b e bs h)
    (fun k aw a b _ e dat P => vprordZ_instrEffect k aw a b e dat P)

theorem instrSimM_evexProrRI : InstrSimForM Enc.encX EvexProrRI := by
  refine instrSimM_mono (fun i hi => ?_)
    (instrSimM_or instrSimM_vprordX (instrSimM_or instrSimM_vprordY instrSimM_vprordZ))
  obtain ⟨aw, a, b, e, h | h | h⟩ := hi
  · exact .inl ⟨aw, a, b, a, e, h⟩
  · exact .inr (.inl ⟨aw, a, b, a, e, h⟩)
  · exact .inr (.inr ⟨aw, a, b, a, e, h⟩)

/-! ## `vpsrld` at 512 bits -/

/-- EVEX `vpsrld zmm, zmm, imm` (any address size). -/
def EvexPsrldZ (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm) (e : ConstExpr),
    i = .avx aw .W512 (.vpsrld (.avx (.zmm a)) (.avx (.zmm b)) e)

/-- The manual (and Kraken's) `vpsrld` result at 512 bits. -/
def psrldZV (z : RegZmms) (b : RegMm) (imm : BitVec 8) : BitVec 512 :=
  (psrldImm (4 * 2 ^ 2) ((z.get512 b).extractLsb' 0 (32 * (4 * 2 ^ 2))) imm).setWidth 512

theorem spec_vpsrldZ (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b : RegMm)
    (e : ConstExpr) (bs : List UInt8)
    (he : Enc.encX.encode L c (.avx aw .W512 (.vpsrld (.avx (.zmm a)) (.avx (.zmm b)) e)) =
      some bs) :
    EvexSpec bs a (fun z => psrldZV z b (BitVec.ofInt 8 (Narrow.immV L c.addr bs e))) := by
  have hbs := encX_lits_imm (e := e) (H := Enc.evexRR 1 1 2 0x72 2 (Enc.mmNum b) (Enc.mmNum a))
    (by simp [Enc.avxForms, Enc.u2Forms, Enc.vecNum32]) he
  refine evexSpec_of (by decide) (mmNum_lt b) (mmNum_lt a) (by decide)
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))
    (by simp [Enc.leBytes]) hbs fun z => ?_
  simp only [evexD, vecResult, zmmAt_zmmVec, setZero_zmmVec, headD_leBytes_one, psrldZV]

theorem vpsrldZ_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W512 (.vpsrld (.avx (.zmm a)) (.avx (.zmm b)) e)) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (psrldZV dat.zmms b (immByte k e)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [psrldZV, ← psrld_eq, ← take_eq_extractLsb']
  exact Iff.rfl

set_option linter.unusedVariables false in
theorem instrSimM_evexPsrldZ : InstrSimForM Enc.encX EvexPsrldZ := by
  refine instrSimM_mono (fun i ⟨aw, a, b, e, h⟩ => ⟨aw, a, b, a, e, h⟩)
    (instrSimM_evexRow (fun aw a b _ e => .avx aw .W512 (.vpsrld (.avx (.zmm a)) (.avx (.zmm b)) e))
      (fun a _ _ => a) (fun z _ b _ imm => psrldZV z b imm)
      (fun L c aw a b _ e bs h => spec_vpsrldZ L c aw a b e bs h)
      (fun k aw a b _ e dat P => vpsrldZ_instrEffect k aw a b e dat P))

/-! ## `vpternlogd` -/

/-- EVEX `vpternlogd dst, src2, src3, imm` at 128, 256 or 512 bits (any address size). -/
def EvexTernRRI (i : Instr) : Prop :=
  ∃ (aw : Width) (a b x : RegMm) (e : ConstExpr),
    i = .avx aw .W128 (.vpternlogd (.avx (.xmm a)) (.avx (.xmm b)) (.avx (.xmm x)) e) ∨
    i = .avx aw .W256 (.vpternlogd (.avx (.ymm a)) (.avx (.ymm b)) (.avx (.ymm x)) e) ∨
    i = .avx aw .W512 (.vpternlogd (.avx (.zmm a)) (.avx (.zmm b)) (.avx (.zmm x)) e)

/-- The manual (and Kraken's) `vpternlogd` result: DEST = `a`, SRC1 = `b` (vvvv), SRC2 = `x`
(r/m). -/
def ternV (LL : Nat) (z : RegZmms) (a b x : RegMm) (imm : BitVec 8) : BitVec 512 :=
  (pternlogd (4 * 2 ^ LL) ((z.get512 a).extractLsb' 0 (32 * (4 * 2 ^ LL)))
    ((z.get512 b).extractLsb' 0 (32 * (4 * 2 ^ LL)))
    ((z.get512 x).extractLsb' 0 (32 * (4 * 2 ^ LL))) imm).setWidth 512

theorem spec_vpternlogd {w : AvxWidth} (ctor : RegMm → AvxReg w) (LL : Nat) (hl : LL < 3)
    (hLL : Enc.evexLL w = LL) (hctor : ∀ r, Enc.vecNum32 (ctor r) = Enc.mmNum r)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b x : RegMm) (e : ConstExpr)
    (bs : List UInt8)
    (he : Enc.encX.encode L c
      (.avx aw w (.vpternlogd (.avx (ctor a)) (.avx (ctor b)) (.avx (ctor x)) e)) = some bs) :
    EvexSpec bs a (fun z => ternV LL z a b x (BitVec.ofInt 8 (Narrow.immV L c.addr bs e))) := by
  have hbs := encX_lits_imm (e := e)
    (H := Enc.evexRR 3 1 LL 0x25 (Enc.mmNum a) (Enc.mmNum x) (Enc.mmNum b))
    (by simp [Enc.avxForms, Enc.u2Forms, hctor, hLL]) he
  refine evexSpec_of (mmNum_lt a) (mmNum_lt x) (mmNum_lt b) hl
    (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))))))
    (by simp [Enc.leBytes]) hbs fun z => ?_
  simp only [evexD, vecResult, zmmAt_zmmVec, setZero_zmmVec, headD_leBytes_one, ternV]

theorem vpternlogdX_instrEffect [Host] (k : Nat) (aw : Width) (a b x : RegMm) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W128 (.vpternlogd (.avx (.xmm a)) (.avx (.xmm b)) (.avx (.xmm x)) e))
      dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (ternV 0 dat.zmms a b x (immByte k e)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [ternV, ← ternaryLogic_eq_pternlogd, ← take_eq_extractLsb', ← take_eq_extractLsb',
    ← take_eq_extractLsb']
  exact Iff.rfl

theorem instrSimM_vpternlogdX : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.vpternlogd (.avx (.xmm a)) (.avx (.xmm b)) (.avx (.xmm x)) e)) :=
  instrSimM_evexRow
    (fun aw a b x e => .avx aw .W128 (.vpternlogd (.avx (.xmm a)) (.avx (.xmm b)) (.avx (.xmm x)) e))
    (fun a _ _ => a) (fun z a b x imm => ternV 0 z a b x imm)
    (fun L c aw a b x e bs h => spec_vpternlogd AvxReg.xmm 0 (by decide) rfl (fun _ => rfl) L c aw a b x e bs h)
    (fun k aw a b x e dat P => vpternlogdX_instrEffect k aw a b x e dat P)

theorem vpternlogdY_instrEffect [Host] (k : Nat) (aw : Width) (a b x : RegMm) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W256 (.vpternlogd (.avx (.ymm a)) (.avx (.ymm b)) (.avx (.ymm x)) e))
      dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (ternV 1 dat.zmms a b x (immByte k e)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [ternV, ← ternaryLogic_eq_pternlogd, ← take_eq_extractLsb', ← take_eq_extractLsb',
    ← take_eq_extractLsb']
  exact Iff.rfl

theorem instrSimM_vpternlogdY : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W256 (.vpternlogd (.avx (.ymm a)) (.avx (.ymm b)) (.avx (.ymm x)) e)) :=
  instrSimM_evexRow
    (fun aw a b x e => .avx aw .W256 (.vpternlogd (.avx (.ymm a)) (.avx (.ymm b)) (.avx (.ymm x)) e))
    (fun a _ _ => a) (fun z a b x imm => ternV 1 z a b x imm)
    (fun L c aw a b x e bs h => spec_vpternlogd AvxReg.ymm 1 (by decide) rfl (fun _ => rfl) L c aw a b x e bs h)
    (fun k aw a b x e dat P => vpternlogdY_instrEffect k aw a b x e dat P)

theorem vpternlogdZ_instrEffect [Host] (k : Nat) (aw : Width) (a b x : RegMm) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W512 (.vpternlogd (.avx (.zmm a)) (.avx (.zmm b)) (.avx (.zmm x)) e))
      dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (ternV 2 dat.zmms a b x (immByte k e)) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [ternV, ← ternaryLogic_eq_pternlogd, ← take_eq_extractLsb', ← take_eq_extractLsb',
    ← take_eq_extractLsb']
  exact Iff.rfl

theorem instrSimM_vpternlogdZ : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W512 (.vpternlogd (.avx (.zmm a)) (.avx (.zmm b)) (.avx (.zmm x)) e)) :=
  instrSimM_evexRow
    (fun aw a b x e => .avx aw .W512 (.vpternlogd (.avx (.zmm a)) (.avx (.zmm b)) (.avx (.zmm x)) e))
    (fun a _ _ => a) (fun z a b x imm => ternV 2 z a b x imm)
    (fun L c aw a b x e bs h => spec_vpternlogd AvxReg.zmm 2 (by decide) rfl (fun _ => rfl) L c aw a b x e bs h)
    (fun k aw a b x e dat P => vpternlogdZ_instrEffect k aw a b x e dat P)

theorem instrSimM_evexTernRRI : InstrSimForM Enc.encX EvexTernRRI := by
  refine instrSimM_mono (fun i hi => ?_)
    (instrSimM_or instrSimM_vpternlogdX (instrSimM_or instrSimM_vpternlogdY instrSimM_vpternlogdZ))
  obtain ⟨aw, a, b, x, e, h | h | h⟩ := hi
  · exact .inl ⟨aw, a, b, x, e, h⟩
  · exact .inr (.inl ⟨aw, a, b, x, e, h⟩)
  · exact .inr (.inr ⟨aw, a, b, x, e, h⟩)

/-! ## `vmovdqu32`, `vmovdqa32` -/

/-- EVEX `vmovdqu32`/`vmovdqa32` between two registers at 128, 256 or 512 bits (any address
size). -/
def EvexMovRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.vmovdqu32 (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W256 (.vmovdqu32 (.avx (.ymm a)) (.avx (.ymm b))) ∨
    i = .avx aw .W512 (.vmovdqu32 (.avx (.zmm a)) (.avx (.zmm b))) ∨
    i = .avx aw .W128 (.vmovdqa32 (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W256 (.vmovdqa32 (.avx (.ymm a)) (.avx (.ymm b))) ∨
    i = .avx aw .W512 (.vmovdqa32 (.avx (.zmm a)) (.avx (.zmm b)))

/-- The manual (and Kraken's) move result: the source's low `32 * KL` bits, zero-extended. -/
def movV (LL : Nat) (z : RegZmms) (b : RegMm) : BitVec 512 :=
  ((z.get512 b).extractLsb' 0 (32 * (4 * 2 ^ LL))).setWidth 512

/-- The bytes of `vmovdqu32` (`pp` = 2) or `vmovdqa32` (`pp` = 1) between registers: `6F` with
the destination in ModRM.reg, or (`swap`) `7F` with the destination in ModRM.rm. -/
theorem spec_vmov {w : AvxWidth} (ctor : RegMm → AvxReg w) (LL : Nat) (hl : LL < 3)
    (hLL : Enc.evexLL w = LL) (hctor : ∀ r, Enc.vecNum32 (ctor r) = Enc.mmNum r) (u : Bool)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b : RegMm) (bs : List UInt8)
    (he : Enc.encX.encode L c (.avx aw w (if u then .vmovdqu32 (.avx (ctor a)) (.avx (ctor b))
      else .vmovdqa32 (.avx (ctor a)) (.avx (ctor b)))) = some bs) :
    EvexSpec bs a (fun z => movV LL z b) := by
  cases hs : c.hint.1.swap
  · have hbs := encX_lits
      (H := Enc.evexRR 1 (if u then 2 else 1) LL 0x6F (Enc.mmNum a) (Enc.mmNum b) 0)
      (by cases u <;> simp [Enc.avxForms, Enc.u2Forms, Enc.u2Forms.evexMov, hctor, hLL, hs]) he
    rw [← List.append_nil (Enc.evexRR ..)] at hbs
    refine evexSpec_of (mmNum_lt a) (mmNum_lt b) (by decide) hl (nimm := 0)
      (op := if u then .vmovdqu32 false else .vmovdqa32 false) (by cases u <;> simp) rfl hbs
      fun z => ?_
    cases u <;> simp only [evexD, vecResult, zmmAt_zmmVec, setZero_zmmVec, movV, ite_true,
      ite_false, Bool.false_eq_true]
  · have hbs := encX_lits
      (H := Enc.evexRR 1 (if u then 2 else 1) LL 0x7F (Enc.mmNum b) (Enc.mmNum a) 0)
      (by cases u <;> simp [Enc.avxForms, Enc.u2Forms, Enc.u2Forms.evexMov, hctor, hLL, hs]) he
    rw [← List.append_nil (Enc.evexRR ..)] at hbs
    refine evexSpec_of (mmNum_lt b) (mmNum_lt a) (by decide) hl (nimm := 0)
      (op := if u then .vmovdqu32 true else .vmovdqa32 true) (by cases u <;> simp) rfl hbs
      fun z => ?_
    cases u <;> simp only [evexD, vecResult, zmmAt_zmmVec, setZero_zmmVec, movV, ite_true,
      ite_false, Bool.false_eq_true]

theorem vmovdqu32X_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W128 (.vmovdqu32 (.avx (.xmm a)) (.avx (.xmm b)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (movV 0 dat.zmms b) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [movV, ← take_eq_extractLsb']
  exact Iff.rfl

set_option linter.unusedVariables false in
theorem instrSimM_vmovdqu32X : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.vmovdqu32 (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSimM_evexRow (fun aw a b _ _ => .avx aw .W128 (.vmovdqu32 (.avx (.xmm a)) (.avx (.xmm b))))
    (fun a _ _ => a) (fun z _ b _ _ => movV 0 z b)
    (fun L c aw a b _ _ bs h => spec_vmov AvxReg.xmm 0 (by decide) rfl (fun _ => rfl) true L c aw a b bs h)
    (fun k aw a b _ _ dat P => vmovdqu32X_instrEffect k aw a b dat P)

theorem vmovdqu32Y_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W256 (.vmovdqu32 (.avx (.ymm a)) (.avx (.ymm b)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (movV 1 dat.zmms b) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [movV, ← take_eq_extractLsb']
  exact Iff.rfl

set_option linter.unusedVariables false in
theorem instrSimM_vmovdqu32Y : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W256 (.vmovdqu32 (.avx (.ymm a)) (.avx (.ymm b)))) :=
  instrSimM_evexRow (fun aw a b _ _ => .avx aw .W256 (.vmovdqu32 (.avx (.ymm a)) (.avx (.ymm b))))
    (fun a _ _ => a) (fun z _ b _ _ => movV 1 z b)
    (fun L c aw a b _ _ bs h => spec_vmov AvxReg.ymm 1 (by decide) rfl (fun _ => rfl) true L c aw a b bs h)
    (fun k aw a b _ _ dat P => vmovdqu32Y_instrEffect k aw a b dat P)

theorem vmovdqu32Z_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W512 (.vmovdqu32 (.avx (.zmm a)) (.avx (.zmm b)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (movV 2 dat.zmms b) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [movV, ← take_eq_extractLsb']
  exact Iff.rfl

set_option linter.unusedVariables false in
theorem instrSimM_vmovdqu32Z : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W512 (.vmovdqu32 (.avx (.zmm a)) (.avx (.zmm b)))) :=
  instrSimM_evexRow (fun aw a b _ _ => .avx aw .W512 (.vmovdqu32 (.avx (.zmm a)) (.avx (.zmm b))))
    (fun a _ _ => a) (fun z _ b _ _ => movV 2 z b)
    (fun L c aw a b _ _ bs h => spec_vmov AvxReg.zmm 2 (by decide) rfl (fun _ => rfl) true L c aw a b bs h)
    (fun k aw a b _ _ dat P => vmovdqu32Z_instrEffect k aw a b dat P)

theorem vmovdqa32X_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W128 (.vmovdqa32 (.avx (.xmm a)) (.avx (.xmm b)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (movV 0 dat.zmms b) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [movV, ← take_eq_extractLsb']
  exact Iff.rfl

set_option linter.unusedVariables false in
theorem instrSimM_vmovdqa32X : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.vmovdqa32 (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSimM_evexRow (fun aw a b _ _ => .avx aw .W128 (.vmovdqa32 (.avx (.xmm a)) (.avx (.xmm b))))
    (fun a _ _ => a) (fun z _ b _ _ => movV 0 z b)
    (fun L c aw a b _ _ bs h => spec_vmov AvxReg.xmm 0 (by decide) rfl (fun _ => rfl) false L c aw a b bs h)
    (fun k aw a b _ _ dat P => vmovdqa32X_instrEffect k aw a b dat P)

theorem vmovdqa32Y_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W256 (.vmovdqa32 (.avx (.ymm a)) (.avx (.ymm b)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (movV 1 dat.zmms b) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [movV, ← take_eq_extractLsb']
  exact Iff.rfl

set_option linter.unusedVariables false in
theorem instrSimM_vmovdqa32Y : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W256 (.vmovdqa32 (.avx (.ymm a)) (.avx (.ymm b)))) :=
  instrSimM_evexRow (fun aw a b _ _ => .avx aw .W256 (.vmovdqa32 (.avx (.ymm a)) (.avx (.ymm b))))
    (fun a _ _ => a) (fun z _ b _ _ => movV 1 z b)
    (fun L c aw a b _ _ bs h => spec_vmov AvxReg.ymm 1 (by decide) rfl (fun _ => rfl) false L c aw a b bs h)
    (fun k aw a b _ _ dat P => vmovdqa32Y_instrEffect k aw a b dat P)

theorem vmovdqa32Z_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W512 (.vmovdqa32 (.avx (.zmm a)) (.avx (.zmm b)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a (movV 2 dat.zmms b) },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rw [movV, ← take_eq_extractLsb']
  exact Iff.rfl

set_option linter.unusedVariables false in
theorem instrSimM_vmovdqa32Z : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b x : RegMm)
    (e : ConstExpr), i = .avx aw .W512 (.vmovdqa32 (.avx (.zmm a)) (.avx (.zmm b)))) :=
  instrSimM_evexRow (fun aw a b _ _ => .avx aw .W512 (.vmovdqa32 (.avx (.zmm a)) (.avx (.zmm b))))
    (fun a _ _ => a) (fun z _ b _ _ => movV 2 z b)
    (fun L c aw a b _ _ bs h => spec_vmov AvxReg.zmm 2 (by decide) rfl (fun _ => rfl) false L c aw a b bs h)
    (fun k aw a b _ _ dat P => vmovdqa32Z_instrEffect k aw a b dat P)

theorem instrSimM_evexMovRR : InstrSimForM Enc.encX EvexMovRR := by
  refine instrSimM_mono (fun i hi => ?_)
    (instrSimM_or instrSimM_vmovdqu32X (instrSimM_or instrSimM_vmovdqu32Y
      (instrSimM_or instrSimM_vmovdqu32Z (instrSimM_or instrSimM_vmovdqa32X
        (instrSimM_or instrSimM_vmovdqa32Y instrSimM_vmovdqa32Z)))))
  obtain ⟨aw, a, b, h | h | h | h | h | h⟩ := hi
  · exact .inl ⟨aw, a, b, a, .int64 0, h⟩
  · exact .inr (.inl ⟨aw, a, b, a, .int64 0, h⟩)
  · exact .inr (.inr (.inl ⟨aw, a, b, a, .int64 0, h⟩))
  · exact .inr (.inr (.inr (.inl ⟨aw, a, b, a, .int64 0, h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨aw, a, b, a, .int64 0, h⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨aw, a, b, a, .int64 0, h⟩))))

end KrakenRefinement.Manual
