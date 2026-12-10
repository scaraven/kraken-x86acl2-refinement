import KrakenRefinement.Manual.Sim.Vpsrld
import KrakenRefinement.Manual.Sim.LegacyDispatch
import KrakenRefinement.Model.Forms.ExtMisc.Bswap
import KrakenRefinement.Model.Forms.NopAlign.Prefix

/-!
# Stage U2: the legacy SSE forms over `xstepM`

`pshufb`, `palignr`, `pblendw` (`66 [REX] 0F 38 00 /r`, `66 [REX] 0F 3A 0F /r ib`,
`66 [REX] 0F 3A 0E /r ib`) and `sha256rnds2`, `sha256msg1`, `sha256msg2` (`[REX] 0F 38 CB/CC/CD
/r`, `sha256rnds2` reading xmm0 implicitly) between two xmm registers, under `Enc.encX`: the
destination in ModRM.reg, the source in ModRM.rm.
* the model fails on these bytes: its decoder reaches `two_byte_opcode_execute` on the escape
  byte `38`/`3A` without reading a ModRM, which fetches the third opcode byte and reaches only
  `x86_fault` or `x86_model_error` for these six opcodes (`xstep_none_legacy3`,
  `three_byte_error`);
* `decodeM` intercepts them (`decodeM_legacy`), and `execM` replaces bits 127:0 of the
  destination by the SDM operation (`Manual/Sdm.lean`) and keeps bits 511:128;
* Kraken's `setAvxLegacy` writes its operation to bits 127:0 and keeps the rest; its operations
  are the SDM's by `Manual/Agree.lean`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.NopAlign
open KrakenRefinement.Model.ExtMisc
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Manual

/-! ## The forms -/

/-- Legacy `pshufb`, `palignr`, `pblendw` between xmm registers (any address size). -/
def SseShufRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm) (e : ConstExpr),
    i = .avx aw .W128 (.pshufb (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W128 (.palignr (.avx (.xmm a)) (.avx (.xmm b)) e) ∨
    i = .avx aw .W128 (.pblendw (.avx (.xmm a)) (.avx (.xmm b)) e)

/-- `sha256rnds2`, `sha256msg1`, `sha256msg2` between xmm registers (any address size). -/
def ShaRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.sha256rnds2 (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W128 (.sha256msg1 (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W128 (.sha256msg2 (.avx (.xmm a)) (.avx (.xmm b)))

/-! ## Encoding -/

/-- The bytes of a legacy register form `pre [REX] 0F esc opc ModRM tail` the encoder emits for an
operation whose candidate forms are `sseRR pre esc opc` (`Encoder/Vex.lean`). `tail` is empty, or
the immediate byte. -/
theorem encX_sseRR {L : Labels} {c : EncCtx Enc.encX.Hint} {aw : Width}
    {op : AvxOperation .W128} {pre : List UInt8} {esc opc : UInt8} {a b : RegMm}
    {tails : List (List Enc.Piece)} {e : ConstExpr} (nimm : Nat)
    (htl : nimm = 0 ∧ tails = [[]] ∨ nimm = 1 ∧ tails = [[Enc.imm8 e]])
    (hf : Enc.avxForms aw c.hint op = Enc.sseRR pre esc opc (.avx (.xmm a)) (.avx (.xmm b)) tails)
    {bs : List UInt8} (he : Enc.encX.encode L c (.avx aw .W128 op) = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧ ∃ rx tail,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) false (decide (8 ≤ Enc.mmNum b)) false false =
        some rx ∧ bs = pre ++ rx ++ [0x0f, esc, opc, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)] ++
          tail ∧
      (nimm = 0 ∧ tail = [] ∨ nimm = 1 ∧ tail = Enc.leBytes (Narrow.immV L c.addr bs e) 1) := by
  have he' := encX_avx he
  rw [hf] at he'
  simp only [Enc.sseRR] at he'
  cases ha : Enc.vecNum (.xmm a) with
  | none => simp [ha] at he'
  | some na =>
    cases hb : Enc.vecNum (.xmm b) with
    | none => simp [ha, hb] at he'
    | some nb =>
      obtain ⟨rfl, ha'⟩ := vecNum_xmm ha
      obtain ⟨rfl, hb'⟩ := vecNum_xmm hb
      refine ⟨ha', hb', ?_⟩
      simp only [ha, hb, Option.bind_eq_bind, Option.bind_some, Enc.withModRM, Enc.vecMod,
        Bool.or_false] at he'
      cases hr : Enc.rex false (decide (8 ≤ Enc.mmNum a)) false (decide (8 ≤ Enc.mmNum b)) false
          false with
      | none => simp [hr] at he'
      | some rx =>
        simp only [hr, Option.bind_some, List.nil_append] at he'
        obtain ⟨cand, hc, hres⟩ := firstFit_mem he'
        rcases htl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
            List.append_nil, List.mem_singleton] at hc
          subst hc
          rw [resolve_eq, show Enc.lits (pre ++ rx ++ [0x0f, esc, opc]) ++
              [Enc.Piece.lit (Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b))] =
              Enc.lits (pre ++ rx ++ [0x0f, esc, opc, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)]) by
              simp [Enc.lits], mapM_lits] at hres
          simp only [Option.map_some, Option.some.injEq] at hres
          exact ⟨rx, [], rfl, by rw [← hres, flatten_map_singleton, List.append_nil],
            .inl ⟨rfl, rfl⟩⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
            List.append_nil, List.mem_singleton] at hc
          subst hc
          rw [show Enc.lits (pre ++ rx ++ [0x0f, esc, opc]) ++
              [Enc.Piece.lit (Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b))] ++ [Enc.imm8 e] =
              Enc.lits (pre ++ rx ++ [0x0f, esc, opc, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)]) ++
                [Enc.imm8 e] by simp [Enc.lits]] at hres
          exact ⟨rx, _, rfl, (Narrow.resolve_imm hres).1, .inr ⟨rfl, rfl⟩⟩

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (a b : RegMm) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's effect of a legacy register form whose result is `F dst src xmm0 imm` on bits 127:0
of the destination. -/
abbrev legEff (F : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 8 → BitVec 128) : Prop :=
  P ⟨{ dat with zmms := dat.zmms.set512 a ((dat.zmms.get512 a).replaceLow
        (F ((dat.zmms.get512 a).extractLsb' 0 128) ((dat.zmms.get512 b).extractLsb' 0 128)
          ((dat.zmms.get512 .mm0).extractLsb' 0 128) (immByte k e))) },
     Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩

theorem pshufb_instrEffect :
    (instrEffect k (.avx aw .W128 (.pshufb (.avx (.xmm a)) (.avx (.xmm b)))) dat).All P ↔
    legEff k a b e dat P (fun d s _ _ => pshufb128 d s) := by
  simp only [legEff, ← shuffleBytes_eq_pshufb128, ← take_eq_extractLsb']
  exact Iff.rfl

theorem palignr_instrEffect :
    (instrEffect k (.avx aw .W128 (.palignr (.avx (.xmm a)) (.avx (.xmm b)) e)) dat).All P ↔
    legEff k a b e dat P (fun d s _ i => palignr128 d s i) := by
  simp only [legEff, ← alignBytes_eq_palignr128, ← take_eq_extractLsb']
  exact Iff.rfl

theorem pblendw_instrEffect :
    (instrEffect k (.avx aw .W128 (.pblendw (.avx (.xmm a)) (.avx (.xmm b)) e)) dat).All P ↔
    legEff k a b e dat P (fun d s _ i => pblendw128 d s i) := by
  simp only [legEff, ← blendWords_eq_pblendw128, ← take_eq_extractLsb']
  exact Iff.rfl

theorem sha256rnds2_instrEffect :
    (instrEffect k (.avx aw .W128 (.sha256rnds2 (.avx (.xmm a)) (.avx (.xmm b)))) dat).All P ↔
    legEff k a b e dat P (fun d s x _ => sha256rnds2 d s x) := by
  simp only [legEff, ← rounds2_eq, ← take_eq_extractLsb']
  exact Iff.rfl

theorem sha256msg1_instrEffect :
    (instrEffect k (.avx aw .W128 (.sha256msg1 (.avx (.xmm a)) (.avx (.xmm b)))) dat).All P ↔
    legEff k a b e dat P (fun d s _ _ => sha256msg1 d s) := by
  simp only [legEff, ← msg1_eq, ← take_eq_extractLsb']
  exact Iff.rfl

theorem sha256msg2_instrEffect :
    (instrEffect k (.avx aw .W128 (.sha256msg2 (.avx (.xmm a)) (.avx (.xmm b)))) dat).All P ↔
    legEff k a b e dat P (fun d s _ _ => sha256msg2 d s) := by
  simp only [legEff, ← msg2_eq, ← take_eq_extractLsb']
  exact Iff.rfl

end Kraken

/-! ## Model side: the model has no semantics for these bytes -/

variable [SailChoice]

/-- The model fails on `pre [REX] 0F esc opc …` with `pre` empty or `66` and `esc opc` one of
stage U2's three-byte opcodes (`U2Op3`). -/
theorem xstep_none_legacy3 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx rest bs : List UInt8} {esc opc : UInt8}
    (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hop : U2Op3 esc.toBitVec opc.toBitVec)
    (hbs : bs = pre ++ rx ++ [0x0F, esc] ++ opc :: rest)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    xstep σ = none := by
  have hesc : esc.toBitVec = 0x38#8 ∨ esc.toBitVec = 0x3A#8 := by
    rcases hop with ⟨he, -⟩ | ⟨he, -⟩ <;> simp [he]
  replace hbs : bs = pre ++ rx ++ [0x0F, esc] ++ (opc :: rest) := hbs
  generalize hrest : opc :: rest = rest' at hbs
  have hr1 : 1 ≤ rest'.length := by rw [← hrest]; simp
  subst hbs
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hlen : (pre ++ rx ++ [(0x0F : UInt8), esc] ++ rest').length =
      pre.length + rx.length + 2 + rest'.length := by simp; omega
  have hb' : ∀ j (hj : j < pre.length + rx.length + 2 + rest'.length) (v : UInt8),
      (pre ++ rx ++ [(0x0F : UInt8), esc] ++ rest')[j]'(by omega) = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j (by omega), hv]
  rw [hlen] at hc
  have key : ∀ (p : Nat) (pf : BitVec 52) (rex : BitVec 8), p = pre.length + rx.length →
      (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ = .ok (pf, rex) σ →
      _get_prefixes_num pf = BitVec.ofNat 4 p → _get_prefixes_nxt pf = 0x0F#8 →
      _get_prefixes_adr pf = 0#8 → xstep σ = none := by
    intro p pf rex hp hpr hnum hnxt hadr
    have hf := fde_pre_plain_run h hrip p (by omega) (fun k hk => hc k (by omega)) hpr hnum hnxt
      hadr (by decide) (by decide) (by decide)
    have hesc' : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 1))]? = some esc.toBitVec :=
      hb' (p + 1) (by omega) esc (by
        subst hp
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp)
    have hmp : two_byte_opcode_modr_m_p .Mode_64bit
        (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit esc.toBitVec pf)
        esc.toBitVec = false := by
      rcases hesc with he | he <;> rw [he]
      · exact (three_byte_no_modrm _).1
      · exact (three_byte_no_modrm _).2
    have hcr : (esc.toBitVec == 32#8 || (esc.toBitVec == 33#8 || (esc.toBitVec == 34#8 ||
        esc.toBitVec == 35#8))) = false := by rcases hesc with he | he <;> rw [he] <;> decide
    rw [dispatch_0F, twobyte_plain_run h hrip (p + 1) (fun k hk => hc k (by omega)) hadr hesc'
      hmp hcr] at hf
    have hopc : σ.mem[memKey (pc + BitVec.ofNat 64 (p + 1 + 1))]? = some opc.toBitVec :=
      hb' (p + 1 + 1) (by omega) opc (by
        subst hp hrest
        rw [List.getElem_append_right (by simp; omega)]
        simp [show pre.length + rx.length + 1 + 1 - (pre.length + (rx.length + 2)) = 0 by omega])
    rw [two_byte_three_byte _ _ _ _ _ _ _ _ hesc] at hf
    obtain ⟨e, σ', he⟩ := three_byte_error h hrip _ hopc hop _ pf rex
    exact xstep_none_of_error (hf.trans he)
  have h0 : ∀ (v : UInt8), (pre ++ rx ++ [(0x0F : UInt8), esc] ++ rest')[0]'(by simp; omega) = v →
      σ.mem[memKey pc]? = some v.toBitVec := fun v hv => by simpa using hb' 0 (by omega) v hv
  rcases hpre with rfl | rfl <;> rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hp := pre_none_run h hrip (op := 0x0F#8) (h0 0x0F rfl) (by decide) (by decide)
    exact key 0 _ _ rfl hp (pfOf_num _ _) (pfOf_nxt _ _) (pfOf_adr _ _)
  · have hp := pre_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 y rfl) (hb' 1 (by simp; omega) 0x0F rfl) hy1 hy2 (by decide) (by decide)
    exact key 1 _ _ rfl hp (pfOf_num _ _) (pfOf_nxt _ _) (pfOf_adr _ _)
  · have hp := pre1_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 0x66 rfl) (hb' 1 (by simp; omega) 0x0F rfl) (by decide) (by decide)
    exact key 1 _ _ rfl hp (pf66_num _ _) (pf66_nxt _ _) (pf66_adr _ _)
  · have hp := pre_66_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (h0 0x66 rfl) (hb' 1 (by simp; omega) y rfl) (hb' 2 (by simp; omega) 0x0F rfl) hy1 hy2
      (by decide) (by decide)
    exact key 2 _ _ rfl hp (pf66_num _ _) (pf66_nxt _ _) (pf66_adr _ _)

/-! ## `decodeM` on the encoder's bytes -/

/-- A decoded legacy instruction with register numbers `reg`, `rm`. -/
def legD (op : MOp) (reg rm : Nat) (imm : BitVec 8) (len : Nat) : MDec :=
  { op, enc := .legacy, KL := 4, reg := BitVec.ofNat 5 reg, rm := BitVec.ofNat 5 rm, vvvv := 0,
    imm, len }

omit [SailChoice] in
/-- `decodeM` on the bytes `pre [REX] 0F esc opc ModRM tail` of the six legacy forms (`hform`):
the operation, ModRM.reg and ModRM.rm extended by REX.R and REX.B, the immediate byte (or 0), and
the length. -/
theorem decodeM_legacy {b : Nat → Option (BitVec 8)} {pre rx tail bs : List UInt8}
    {esc opc : UInt8} {ra rb : Nat} (ha : ra < 16) (hb : rb < 16) {op : MOp} {nimm : Nat}
    (hrx : Enc.rex false (decide (8 ≤ ra)) false (decide (8 ≤ rb)) false false = some rx)
    (hform : (pre = [0x66] ∧ esc = 0x38 ∧ opc = 0x00 ∧ op = .pshufb ∧ nimm = 0) ∨
      (pre = [0x66] ∧ esc = 0x3A ∧ opc = 0x0F ∧ op = .palignr ∧ nimm = 1) ∨
      (pre = [0x66] ∧ esc = 0x3A ∧ opc = 0x0E ∧ op = .pblendw ∧ nimm = 1) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCB ∧ op = .sha256rnds2 ∧ nimm = 0) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCC ∧ op = .sha256msg1 ∧ nimm = 0) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCD ∧ op = .sha256msg2 ∧ nimm = 0))
    (htail : tail.length = nimm)
    (hbs : bs = pre ++ rx ++ [0x0f, esc, opc, Enc.modrm 3 ra rb] ++ tail)
    (hbb : ∀ j (hj : j < bs.length), b j = some (bs[j]).toBitVec) :
    decodeM b = some (legD op ra rb (tail.headD 0).toBitVec bs.length) := by
  obtain ⟨m1, -, m3, m4⟩ := modrm_dec ra rb ha hb
  subst hbs
  cases hR : decide (8 ≤ ra) <;> cases hB : decide (8 ≤ rb) <;>
    simp only [hR, hB, Enc.rex] at hrx m3 m4 <;> simp at hrx <;> subst hrx <;>
    rcases hform with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    rcases tail with _ | ⟨t, _ | ⟨t2, tl⟩⟩ <;> simp at htail <;>
    simp +decide [decodeM, decodeLegacy, hbb, m1, m3, m4, legD, guard]


/-! ## One form -/

omit [SailChoice] in
theorem headD_leBytes_one (v : Int) : ((Enc.leBytes v 1).headD 0).toBitVec = BitVec.ofInt 8 v := by
  rw [← leBytes_one]; simp [Enc.leBytes]

omit [SailChoice] in
/-- The simulation of a legacy register form over `xstepM`, given its bytes (`henc`), Kraken's
effect (`heff`, the result `F dst src xmm0 imm` in bits 127:0) and the manual result (`hvr`). -/
theorem instrSimM_legacyRow (I : Width → RegMm → RegMm → ConstExpr → Instr) {pre : List UInt8}
    {esc opc : UInt8} {op : MOp} {nimm : Nat}
    (hform : (pre = [0x66] ∧ esc = 0x38 ∧ opc = 0x00 ∧ op = .pshufb ∧ nimm = 0) ∨
      (pre = [0x66] ∧ esc = 0x3A ∧ opc = 0x0F ∧ op = .palignr ∧ nimm = 1) ∨
      (pre = [0x66] ∧ esc = 0x3A ∧ opc = 0x0E ∧ op = .pblendw ∧ nimm = 1) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCB ∧ op = .sha256rnds2 ∧ nimm = 0) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCC ∧ op = .sha256msg1 ∧ nimm = 0) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCD ∧ op = .sha256msg2 ∧ nimm = 0))
    (henc : ∀ (L : Labels) (c : EncCtx Enc.encX.Hint) aw a b e bs,
      Enc.encX.encode L c (I aw a b e) = some bs →
      Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧ ∃ rx tail,
        Enc.rex false (decide (8 ≤ Enc.mmNum a)) false (decide (8 ≤ Enc.mmNum b)) false false =
          some rx ∧ bs = pre ++ rx ++ [0x0f, esc, opc, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)] ++
            tail ∧
        (nimm = 0 ∧ tail = [] ∨ nimm = 1 ∧ tail = Enc.leBytes (Narrow.immV L c.addr bs e) 1))
    (F : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 8 → BitVec 128)
    (hF : nimm = 0 → ∀ d s x i, F d s x i = F d s x 0)
    (heff : ∀ [Host] (k : Nat) aw a b e (dat : MachineData) (P : MachineState → Prop),
      (instrEffect k (I aw a b e) dat).All P ↔ legEff k a b e dat P F)
    (hvr : ∀ (z : RegZmms) (a b : RegMm) (imm : BitVec 8) (len : Nat),
      vecResult (legD op (Enc.mmNum a) (Enc.mmNum b) imm len) (zmmVec z) =
        zmmVec (z.set512 a ((z.get512 a).replaceLow (F ((z.get512 a).extractLsb' 0 128)
          ((z.get512 b).extractLsb' 0 128) ((z.get512 .mm0).extractLsb' 0 128) imm)))) :
    InstrSimForM Enc.encX (fun i => ∃ aw a b e, i = I aw a b e) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hb, rx, tail, hrex, hbs', htl⟩ := henc _ _ aw a b e bs hbs
  obtain ⟨-, -, -, -, -, hrx⟩ := rex_rxv hrex
  rw [heff] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hpre : pre = [] ∨ pre = [0x66] := by
    rcases hform with h | h | h | h | h | h <;> simp [h.1]
  have hesc : esc.toBitVec = 0x38#8 ∨ esc.toBitVec = 0x3A#8 := by
    rcases hform with h | h | h | h | h | h <;> simp [h.2.1]
  have htlen : tail.length = nimm := by rcases htl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Enc.leBytes]
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hnl : nimm ≤ 1 := by rcases htl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hbl : bs.length = pre.length + rx.length + 4 + tail.length := by rw [hbs']; simp; omega
  -- the model fails
  have hop : U2Op3 esc.toBitVec opc.toBitVec := by
    rcases hform with h | h | h | h | h | h <;> simp [U2Op3, h.2.1, h.2.2.1]
  have hx : xstep σ = none := xstep_none_legacy3 hR.mode hR.pc.1 hpre hrx hop
    (rest := [Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)] ++ tail) (by rw [hbs']; simp)
    hbytes hcan
  -- the manual semantics intercepts the bytes
  have hdm := decodeM_legacy ha hb hrex hform htlen hbs' (codeByteM_eq hbytes hcan)
  have hi := interceptM_eq hR.mode hR.pc.1 hdm (by simp only [legD]; omega)
    (by simp only [legD]; exact hcan _ (Nat.le_refl _))
  -- the manual step
  have himm : F ((s.data.zmms.get512 a).extractLsb' 0 128) ((s.data.zmms.get512 b).extractLsb' 0 128)
      ((s.data.zmms.get512 .mm0).extractLsb' 0 128) (tail.headD 0).toBitVec =
      F ((s.data.zmms.get512 a).extractLsb' 0 128) ((s.data.zmms.get512 b).extractLsb' 0 128)
      ((s.data.zmms.get512 .mm0).extractLsb' 0 128) (immByte k e) := by
    rcases htl with ⟨h0, -⟩ | ⟨-, rfl⟩
    · rw [hF h0, hF h0 _ _ _ (immByte k e)]
    · congr 1
      rw [headD_leBytes_one, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
      rfl
  have hrun := execM_run_vec hR.mode hR.regs.2 s.pc.toBitVec
    (legD op (Enc.mmNum a) (Enc.mmNum b) (tail.headD 0).toBitVec bs.length)
    (fun _ => by rcases hform with h | h | h | h | h | h <;> simp [legD, h.2.2.2.1])
  rw [hvr, himm] at hrun
  exact sim_zmm_ripM hR (xstepM_manual hx hi hrun) hQ rfl rfl rfl rfl rfl
    (by simp only [legD]; rw [hlen, hpc]; simp) hC.1


/-! ## The six forms -/

omit [SailChoice] in
theorem zmmAt_zmmVec_zero (z : RegZmms) : zmmAt (zmmVec z) 0 = z.get512 .mm0 :=
  zmmAt_zmmVec z .mm0

set_option linter.unusedVariables false in
omit [SailChoice] in
theorem instrSimM_pshufb : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.pshufb (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSimM_legacyRow (fun aw a b e => .avx aw .W128 (.pshufb (.avx (.xmm a)) (.avx (.xmm b))))
    (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ _ _ _ _ e _ h => encX_sseRR (e := e) 0 (.inl ⟨rfl, rfl⟩) rfl h)
    (fun d s _ _ => pshufb128 d s) (fun _ _ _ _ _ => rfl)
    (fun k aw a b e dat P => pshufb_instrEffect k aw a b e dat P)
    (fun z a b imm len => by
      simp only [legD, vecResult, zmmAt_zmmVec, setLegacy_zmmVec])

set_option linter.unusedVariables false in
omit [SailChoice] in
theorem instrSimM_palignr : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.palignr (.avx (.xmm a)) (.avx (.xmm b)) e)) :=
  instrSimM_legacyRow (fun aw a b e => .avx aw .W128 (.palignr (.avx (.xmm a)) (.avx (.xmm b)) e))
    (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
    (fun _ _ _ _ _ e _ h => encX_sseRR (e := e) 1 (.inr ⟨rfl, rfl⟩) rfl h)
    (fun d s _ i => palignr128 d s i) (fun h => absurd h (by decide))
    (fun k aw a b e dat P => palignr_instrEffect k aw a b e dat P)
    (fun z a b imm len => by
      simp only [legD, vecResult, zmmAt_zmmVec, setLegacy_zmmVec])

set_option linter.unusedVariables false in
omit [SailChoice] in
theorem instrSimM_pblendw : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.pblendw (.avx (.xmm a)) (.avx (.xmm b)) e)) :=
  instrSimM_legacyRow (fun aw a b e => .avx aw .W128 (.pblendw (.avx (.xmm a)) (.avx (.xmm b)) e))
    (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
    (fun _ _ _ _ _ e _ h => encX_sseRR (e := e) 1 (.inr ⟨rfl, rfl⟩) rfl h)
    (fun d s _ i => pblendw128 d s i) (fun h => absurd h (by decide))
    (fun k aw a b e dat P => pblendw_instrEffect k aw a b e dat P)
    (fun z a b imm len => by
      simp only [legD, vecResult, zmmAt_zmmVec, setLegacy_zmmVec])

set_option linter.unusedVariables false in
omit [SailChoice] in
theorem instrSimM_sha256rnds2 : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.sha256rnds2 (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSimM_legacyRow (fun aw a b e => .avx aw .W128 (.sha256rnds2 (.avx (.xmm a)) (.avx (.xmm b))))
    (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))))
    (fun _ _ _ _ _ e _ h => encX_sseRR (e := e) 0 (.inl ⟨rfl, rfl⟩) rfl h)
    (fun d s x _ => sha256rnds2 d s x) (fun _ _ _ _ _ => rfl)
    (fun k aw a b e dat P => sha256rnds2_instrEffect k aw a b e dat P)
    (fun z a b imm len => by
      simp only [legD, vecResult, zmmAt_zmmVec, zmmAt_zmmVec_zero, setLegacy_zmmVec])

set_option linter.unusedVariables false in
omit [SailChoice] in
theorem instrSimM_sha256msg1 : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.sha256msg1 (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSimM_legacyRow (fun aw a b e => .avx aw .W128 (.sha256msg1 (.avx (.xmm a)) (.avx (.xmm b))))
    (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
    (fun _ _ _ _ _ e _ h => encX_sseRR (e := e) 0 (.inl ⟨rfl, rfl⟩) rfl h)
    (fun d s _ _ => sha256msg1 d s) (fun _ _ _ _ _ => rfl)
    (fun k aw a b e dat P => sha256msg1_instrEffect k aw a b e dat P)
    (fun z a b imm len => by
      simp only [legD, vecResult, zmmAt_zmmVec, setLegacy_zmmVec])

set_option linter.unusedVariables false in
omit [SailChoice] in
theorem instrSimM_sha256msg2 : InstrSimForM Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm)
    (e : ConstExpr), i = .avx aw .W128 (.sha256msg2 (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSimM_legacyRow (fun aw a b e => .avx aw .W128 (.sha256msg2 (.avx (.xmm a)) (.avx (.xmm b))))
    (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
    (fun _ _ _ _ _ e _ h => encX_sseRR (e := e) 0 (.inl ⟨rfl, rfl⟩) rfl h)
    (fun d s _ _ => sha256msg2 d s) (fun _ _ _ _ _ => rfl)
    (fun k aw a b e dat P => sha256msg2_instrEffect k aw a b e dat P)
    (fun z a b imm len => by
      simp only [legD, vecResult, zmmAt_zmmVec, setLegacy_zmmVec])

/-! ## The two batches -/

omit [SailChoice] in
/-- Legacy `pshufb`, `palignr`, `pblendw` between xmm registers. -/
theorem instrSimM_sseShufRR : InstrSimForM Enc.encX SseShufRR := by
  refine instrSimM_mono (fun i hi => ?_)
    (instrSimM_or instrSimM_pshufb (instrSimM_or instrSimM_palignr instrSimM_pblendw))
  obtain ⟨aw, a, b, e, h | h | h⟩ := hi
  · exact .inl ⟨aw, a, b, e, h⟩
  · exact .inr (.inl ⟨aw, a, b, e, h⟩)
  · exact .inr (.inr ⟨aw, a, b, e, h⟩)

omit [SailChoice] in
/-- `sha256rnds2`, `sha256msg1`, `sha256msg2` between xmm registers. -/
theorem instrSimM_shaRR : InstrSimForM Enc.encX ShaRR := by
  refine instrSimM_mono (fun i hi => ?_)
    (instrSimM_or instrSimM_sha256rnds2 (instrSimM_or instrSimM_sha256msg1 instrSimM_sha256msg2))
  obtain ⟨aw, a, b, h | h | h⟩ := hi
  · exact .inl ⟨aw, a, b, .int64 0, h⟩
  · exact .inr (.inl ⟨aw, a, b, .int64 0, h⟩)
  · exact .inr (.inr ⟨aw, a, b, .int64 0, h⟩)

end KrakenRefinement.Manual
