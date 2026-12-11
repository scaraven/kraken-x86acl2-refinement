import KrakenRefinement.Manual.Sim.DecodeMemSim
import KrakenRefinement.Sim.Forms.AddrAny.SseArith

/-!
# Stage P3: the legacy SSE memory forms over `xstepM`

`pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2` with an xmm destination
and any address-size-64 memory source (`mA : AddrExpr`), under `Enc.encX`
(`pre [REX] 0F esc opc ModRM [SIB] [disp] [ib]`):
* the encoder's bytes (`encX_sseRM`): the operand bytes of stage S7 (`GShape`) after the head
  `pre [REX] 0F esc opc`;
* Kraken: `loadAvx` with `checkAlign := true` reads 16 bytes at `krAddrAny`; at an unaligned
  address its step is `False`, so the address is aligned whenever Kraken's step completes;
* the model fails on the bytes (`xstep_none_legacy3`, stage U2), `decodeM` finds no register
  form and `decodeMemM` the memory form (`decode_legMem`);
* `execMemM` reads the effective address (S7's `operand_any`), the immediate after the
  displacement and the 16 aligned bytes (`execMemM_run_leg`), and writes the SDM operation of
  `Manual/Sdm.lean` to bits 127:0 of the destination; Kraken's operations are the SDM's
  (`Manual/Agree.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Manual

/-! ## Encoding -/

/-- `Sse.enc_sseMem` with the opcode bytes `ops` after the REX byte. -/
theorem enc_sseMemOpsB {L : Labels} {ad : Int64} {pre ops : List UInt8} {reg : Nat}
    {ch : Enc.Choice} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {tl : List Enc.Piece}
    {bs : List UInt8}
    (he : (Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ >>= fun m =>
      Enc.withModRM pre false { num := reg } m ops [tl]) >>= Enc.firstFit L ad = some bs) :
    IxOk ix ∧ ∃ rx T,
      Enc.rex false (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false false =
        some rx ∧
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L ad (pre ++ rx ++ ops) reg b ix e T bs := by
  have key : ∀ X, Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ =
      some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
        (Enc.dispCands .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
      X = ixX ix → ∃ rx T,
      Enc.rex false (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false false =
        some rx ∧
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L ad (pre ++ rx ++ ops) reg b ix e T bs := by
    intro X hm hX
    subst hX
    rw [hm] at he
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.withModRM, Bool.or_false] at he
    cases hr : Enc.rex false (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false false
      with
    | none => simp [hr] at he
    | some rx =>
      simp only [hr, Option.bind_some, List.nil_append] at he
      obtain ⟨T, hT, hc⟩ := ff_shape (H := pre ++ rx ++ ops) he
      refine ⟨rx, T, rfl, hT, ?_⟩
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

/-- `enc_sseMemAny` (stage S7) with the opcode bytes `ops` after the REX byte. -/
theorem enc_sseMemOps {L : Labels} {ad : Int64} {pre ops : List UInt8} {reg : Nat}
    {ch : Enc.Choice} {A : AddrExpr} {tl : List Enc.Piece} {bs : List UInt8}
    (he : (Enc.memMod .W64 ch A >>= fun m =>
      Enc.withModRM pre false { num := reg } m ops [tl]) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ ∃ rx T,
      Enc.rex false (decide (8 ≤ reg)) (ixX A.idx) (baseB A) false false = some rx ∧
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L ad (pre ++ rx ++ ops) reg A T bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    obtain ⟨hok, rx, T, hr, hT, hs⟩ := enc_sseMemOpsB he
    exact ⟨⟨hok, fun h => by cases h⟩, rx, T, hr, hT, hs⟩
  | some .rip =>
    cases ix with
    | some ai => simp [Enc.memMod] at he
    | none =>
      rw [memMod_rip] at he
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.withModRM, Bool.or_false] at he
      cases hr : Enc.rex false (decide (8 ≤ reg)) false false false false with
      | none => simp [hr] at he
      | some rx =>
        simp only [hr, Option.bind_some, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.map_cons, List.map_nil, List.append_nil] at he
        obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := pre ++ rx ++ ops) (S := []) he
        exact ⟨⟨trivial, fun _ => rfl⟩, rx, T, hr, hT, by simpa [GShape] using hs, hv⟩
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.memMod] at he
        · exact hx
    rw [memMod_nobase _ _ _ hok] at he
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.withModRM, Bool.or_false] at he
    cases hr : Enc.rex false (decide (8 ≤ reg)) (ixX ix) false false false with
    | none => simp [hr] at he
    | some rx =>
      simp only [hr, Option.bind_some, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.map_cons, List.map_nil, List.append_nil] at he
      obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := pre ++ rx ++ ops) (S := [sibN ix]) he
      refine ⟨⟨hok, fun h => by cases h⟩, rx, T, hr, hT, by simpa [GShape] using hs, ?_⟩
      simpa [Enc.dispFits, Enc.dispVal] using hv

/-- The bytes of a legacy memory form `pre [REX] 0F esc opc /r tail` the encoder emits for an
operation whose candidate forms are `sseRM .W64 h pre esc opc` (`Encoder/Vex.lean`). -/
theorem encX_sseRM {L : Labels} {c : EncCtx Enc.encX.Hint} {op : AvxOperation .W128}
    {pre : List UInt8} {esc opc : UInt8} {a : RegMm} {mA : AddrExpr}
    {tails : List (List Enc.Piece)} {e : ConstExpr} (nimm : Nat)
    (htl : nimm = 0 ∧ tails = [[]] ∨ nimm = 1 ∧ tails = [[Enc.imm8 e]])
    (hf : Enc.avxForms .W64 c.hint op =
      Enc.sseRM .W64 c.hint.1 pre esc opc (.avx (.xmm a)) (.mem mA) tails)
    {bs : List UInt8} (he : Enc.encX.encode L c (.avx .W64 .W128 op) = some bs) :
    Enc.mmNum a < 16 ∧ AOk mA ∧ ∃ rx T,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx) (baseB mA) false false = some rx ∧
      GShape L c.addr (pre ++ rx ++ [0x0f, esc, opc]) (Enc.mmNum a) mA T bs ∧
      (nimm = 0 ∧ T = [] ∨ nimm = 1 ∧ T = Enc.leBytes (Narrow.immV L c.addr bs e) 1) := by
  have he' := encX_avx he
  rw [hf] at he'
  simp only [Enc.sseRM] at he'
  obtain ⟨ha, he''⟩ := vecNum_xmm_some (f := fun n => (Enc.memMod .W64 c.hint.1.disp mA >>= fun m =>
    Enc.withModRM pre false { num := n } m [0x0f, esc, opc] tails) >>= Enc.firstFit L c.addr)
    (by simpa only [Option.bind_eq_bind, Option.bind_assoc] using he')
  rcases htl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hok, rx, T, hr, hT, hsh⟩ := enc_sseMemOps (tl := []) he''
    obtain rfl := tail_nil hT
    exact ⟨ha, hok, rx, [], hr, hsh, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨hok, rx, T, hr, hT, hsh⟩ := enc_sseMemOps (tl := [Enc.imm8 e]) he''
    obtain ⟨rfl, -⟩ := tail_num hT
    exact ⟨ha, hok, rx, _, hr, hsh, .inr ⟨rfl, rfl⟩⟩

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

/-- Kraken's effect of a legacy memory form: the aligned 16-byte load at the operand's address,
then the result `F dst src xmm0 imm` in bits 127:0 of the destination. -/
abbrev legMemEff (F : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 8 → BitVec 128) : Prop :=
  (dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) .W128 (fun v d' => .done ⟨{ d' with
    zmms := d'.zmms.set512 a ((d'.zmms.get512 a).replaceLow
      (F ((d'.zmms.get512 a).extractLsb' 0 128) v ((d'.zmms.get512 .mm0).extractLsb' 0 128)
        (immByte k e))) },
    Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) true).All P

theorem pshufbM_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.pshufb (.avx (.xmm a)) (.mem mA))) dat).All P ↔
    legMemEff k a mA e dat P (fun d s _ _ => pshufb128 d s) := by
  simp only [legMemEff, ← shuffleBytes_eq_pshufb128, ← take_eq_extractLsb']
  exact Iff.rfl

theorem palignrM_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.palignr (.avx (.xmm a)) (.mem mA) e)) dat).All P ↔
    legMemEff k a mA e dat P (fun d s _ i => palignr128 d s i) := by
  simp only [legMemEff, ← alignBytes_eq_palignr128, ← take_eq_extractLsb']
  exact Iff.rfl

theorem pblendwM_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.pblendw (.avx (.xmm a)) (.mem mA) e)) dat).All P ↔
    legMemEff k a mA e dat P (fun d s _ i => pblendw128 d s i) := by
  simp only [legMemEff, ← blendWords_eq_pblendw128, ← take_eq_extractLsb']
  exact Iff.rfl

theorem sha256rnds2M_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.sha256rnds2 (.avx (.xmm a)) (.mem mA))) dat).All P ↔
    legMemEff k a mA e dat P (fun d s x _ => sha256rnds2 d s x) := by
  simp only [legMemEff, ← rounds2_eq, ← take_eq_extractLsb']
  exact Iff.rfl

theorem sha256msg1M_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.sha256msg1 (.avx (.xmm a)) (.mem mA))) dat).All P ↔
    legMemEff k a mA e dat P (fun d s _ _ => sha256msg1 d s) := by
  simp only [legMemEff, ← msg1_eq, ← take_eq_extractLsb']
  exact Iff.rfl

theorem sha256msg2M_instrEffect :
    (instrEffect k (.avx .W64 .W128 (.sha256msg2 (.avx (.xmm a)) (.mem mA))) dat).All P ↔
    legMemEff k a mA e dat P (fun d s _ _ => sha256msg2 d s) := by
  simp only [legMemEff, ← msg2_eq, ← take_eq_extractLsb']
  exact Iff.rfl

end Kraken

/-! ## One form -/

theorem regNum_ofNat (r : Nat) (hr : r < 16) :
    regNum false (decide (8 ≤ r)) (BitVec.ofNat 3 r) = BitVec.ofNat 5 r := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 16, a.val = r := ⟨⟨r, hr⟩, rfl⟩
  revert a; decide

theorem isAligned16_mod {x : BitVec 64} (h : isAligned 16 x = true) : x.toNat % 16 = 0 := by
  simpa [isAligned] using h

/-- The simulation of a legacy memory form over `xstepM`, given its bytes (`henc`), Kraken's
effect (`heff`, the result `F dst src xmm0 imm` in bits 127:0) and the manual result (`hvr`). -/
theorem instrSimM_legMemRow (I : RegMm → AddrExpr → ConstExpr → Instr) {pre : List UInt8}
    {esc opc : UInt8} {op : MOp} {nimm : Nat}
    (hform : (pre = [0x66] ∧ esc = 0x38 ∧ opc = 0x00 ∧ op = .pshufb ∧ nimm = 0) ∨
      (pre = [0x66] ∧ esc = 0x3A ∧ opc = 0x0F ∧ op = .palignr ∧ nimm = 1) ∨
      (pre = [0x66] ∧ esc = 0x3A ∧ opc = 0x0E ∧ op = .pblendw ∧ nimm = 1) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCB ∧ op = .sha256rnds2 ∧ nimm = 0) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCC ∧ op = .sha256msg1 ∧ nimm = 0) ∨
      (pre = [] ∧ esc = 0x38 ∧ opc = 0xCD ∧ op = .sha256msg2 ∧ nimm = 0))
    (henc : ∀ (L : Labels) (c : EncCtx Enc.encX.Hint) a mA e bs,
      Enc.encX.encode L c (I a mA e) = some bs →
      Enc.mmNum a < 16 ∧ AOk mA ∧ ∃ rx T,
        Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx) (baseB mA) false false = some rx ∧
        GShape L c.addr (pre ++ rx ++ [0x0f, esc, opc]) (Enc.mmNum a) mA T bs ∧
        (nimm = 0 ∧ T = [] ∨ nimm = 1 ∧ T = Enc.leBytes (Narrow.immV L c.addr bs e) 1))
    (F : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 8 → BitVec 128)
    (hF : nimm = 0 → ∀ d s x i, F d s x i = F d s x 0)
    (heff : ∀ [Host] (k : Nat) a mA e (dat : MachineData) (P : MachineState → Prop),
      (instrEffect k (I a mA e) dat).All P ↔ legMemEff k a mA e dat P F)
    (hvr : ∀ (z : RegZmms) (a : RegMm) (src : BitVec 128) (imm : BitVec 8),
      memOpResult op (zmmVec z) (BitVec.ofNat 5 (Enc.mmNum a)) src imm =
        zmmVec (z.set512 a ((z.get512 a).replaceLow (F ((z.get512 a).extractLsb' 0 128) src
          ((z.get512 .mm0).extractLsb' 0 128) imm)))) :
    InstrSimForM Enc.encX (fun i => ∃ a mA e, i = I a mA e) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hok, rx, T, hrex, hsh, hT⟩ := henc _ _ a mA e bs hbs
  generalize hvv : Narrow.immV _ _ bs e = v at hT
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [heff] at hstep
  obtain ⟨hal, bs1, hl1, hstep⟩ := loadAvx_all hstep
  have hal' := hal rfl
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hl1 hal'
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  generalize hmbv : (Enc.modrm md (Enc.mmNum a) (rmG mA)).toBitVec = mb at hmbm hsib hmod3 hreg hea
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpre : pre = [] ∨ pre = [0x66] := by
    rcases hform with h | h | h | h | h | h <;> simp [h.1]
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hP : (pre ++ rx ++ [(0x0f : UInt8), esc, opc]).length = pre.length + rx.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hTl : T.length = nimm := by
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Enc.leBytes]
  have hnl : nimm ≤ 1 := by rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  rw [hP, hTl] at hl
  -- the model fails
  have hop : U2Op3 esc.toBitVec opc.toBitVec := by
    rcases hform with h | h | h | h | h | h <;> simp [U2Op3, h.2.1, h.2.2.1]
  have hx : xstep σ = none := xstep_none_legacy3 hm hrip hpre hrx hop (rest := t)
    (by rw [ht]; simp) hbytes hcan
  -- the decoders
  have hcb := codeByteM_eq hbytes hcan
  have hsib4 : sN = (if rmOf mb = 4 then 1 else 0) ∧
      (rmOf mb = 4 → codeByteM σ s.pc.toBitVec (pre.length + rx.length + 4) = some sb) ∧
      (rmOf mb ≠ 4 → sb = 0) := by
    rw [sib_p_rmOf hmod3] at hsib
    rcases hsib with ⟨rfl, h4, rfl⟩ | ⟨rfl, h4, hm4⟩
    · have : ¬ rmOf mb = 4#3 := by simpa using h4
      simp [this]
    · have : rmOf mb = 4#3 := by simpa using h4
      refine ⟨by simp [this], fun _ => ?_, fun h => absurd this h⟩
      rw [hP] at hm4
      simp only [codeByteM, hcan _ (show pre.length + rx.length + 4 ≤ bs.length by omega),
        ↓reduceIte]
      exact hm4
  obtain ⟨hsN, hsibb, hsb0⟩ := hsib4
  have hmc : codeByteM σ s.pc.toBitVec (pre.length + rx.length + 3) = some mb := by
    rw [hP] at hmbm
    simp only [codeByteM, hcan _ (show pre.length + rx.length + 3 ≤ bs.length by omega),
      ↓reduceIte]
    exact hmbm
  have hmod : modOf mb ≠ 3 := by rw [modOf_get]; exact hmod3
  obtain ⟨hdm, hdmm⟩ := decode_legMem hrex hform (fun j hj => by
      rw [hcb j (by rw [ht]; simp only [List.length_append] at hj ⊢; omega)]
      congr 2
      simp only [ht]
      exact List.getElem_append_left hj) hmc hmod hsibb hsb0
  obtain ⟨hi, him⟩ := intercept_mem hm hrip hdm hdmm
  -- the manual handler
  have hM : pre.length + rx.length + 4 + (if rmOf mb = 4 then 1 else 0) =
      (pre ++ rx ++ [(0x0f : UInt8), esc, opc]).length + 1 + sN := by rw [hP, hsN]
  have hea' := hea _ (BitVec.ofNat 3 nimm) hM (by
    rw [hTl]; rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
  rw [← rmOf_get, ← modOf_get] at hea'
  have hblen : bs.length = pre.length + rx.length + 4 + (if rmOf mb = 4 then 1 else 0) + n +
      nimm := by rw [← hsN]; omega
  obtain ⟨ib, himm, hib⟩ : ∃ ib : BitVec 8, (nimm = 0 ∧ ib = 0 ∨ nimm = 1 ∧
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
        (pre.length + rx.length + 4 + (if rmOf mb = 4 then 1 else 0) + n))]? = some ib) ∧
      F ((s.data.zmms.get512 a).extractLsb' 0 128) (BitVec.ofInt 128 (Int.ofBytes bs1))
        ((s.data.zmms.get512 .mm0).extractLsb' 0 128) ib =
      F ((s.data.zmms.get512 a).extractLsb' 0 128) (BitVec.ofInt 128 (Int.ofBytes bs1))
        ((s.data.zmms.get512 .mm0).extractLsb' 0 128) (immByte k e) := by
    rcases hT with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
    · exact ⟨0, .inl ⟨h0, rfl⟩, by rw [hF h0, hF h0 _ _ _ (immByte k e)]⟩
    · refine ⟨BitVec.ofInt 8 v, .inr ⟨h1, ?_⟩, ?_⟩
      · have hXl : X.length = bs.length - 1 := by
          have := congrArg List.length hXT
          rw [List.length_append] at this; simp [Enc.leBytes] at this; omega
        rw [hbytes _ (by omega), ← leBytes_one]
        congr 2
        simp only [hXT]
        rw [List.getElem_append_right (by omega)]
        simp [hXl, Enc.leBytes, show pre.length + rx.length + 4 + (if rmOf mb = 4 then 1 else 0)
          + n - (bs.length - 1) = 0 by omega]
      · congr 1
        rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
        rfl
  have hop' : op = .pshufb ∨ op = .palignr ∨ op = .pblendw ∨ op = .sha256rnds2 ∨
      op = .sha256msg1 ∨ op = .sha256msg2 := by
    rcases hform with h | h | h | h | h | h <;> simp [h.2.2.2.1]
  have hrun := execMemM_run_leg hm hrip hz (MemDec.mk op .legacy 4
    (regNum false (decide (8 ≤ Enc.mmNum a)) (regOf mb)) (rxv rx) mb sb
    (pre.length + rx.length + 4 + (if rmOf mb = 4 then 1 else 0)) nimm) hop' hea'
    (by dsimp only; omega)
    (by dsimp only; rw [← hblen]; exact hcan _ (Nat.le_refl _)) himm
    (isAligned16_mod hal') hcw (fun j => (bs1[j]?.getD 0).toBitVec) hmb
  have hx2 := xstepM_manualMem hx hi him hrun
  have hreg' : regOf mb = BitVec.ofNat 3 (Enc.mmNum a) := by rw [regOf_get]; exact hreg
  simp only [hreg', regNum_ofNat _ ha, rbAccN_ofBytes] at hx2
  rw [hvr, hib] at hx2
  exact sim_zmm_ripM hR hx2 hQ rfl rfl rfl rfl rfl (by rw [← hblen, hlen, hpc]; simp) hC.1

/-! ## The six forms -/

set_option linter.unusedVariables false in
theorem instrSimM_pshufbM : InstrSimForM Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr)
    (e : ConstExpr), i = .avx .W64 .W128 (.pshufb (.avx (.xmm a)) (.mem mA))) :=
  instrSimM_legMemRow (fun a mA e => .avx .W64 .W128 (.pshufb (.avx (.xmm a)) (.mem mA)))
    (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ _ _ _ e _ h => encX_sseRM (e := e) 0 (.inl ⟨rfl, rfl⟩) rfl h)
    (fun d s _ _ => pshufb128 d s) (fun _ _ _ _ _ => rfl)
    (fun k a mA e dat P => pshufbM_instrEffect k a mA e dat P)
    (fun z a src imm => by simp only [memOpResult, zmmAt_zmmVec, setLegacy_zmmVec])

set_option linter.unusedVariables false in
theorem instrSimM_palignrM : InstrSimForM Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr)
    (e : ConstExpr), i = .avx .W64 .W128 (.palignr (.avx (.xmm a)) (.mem mA) e)) :=
  instrSimM_legMemRow (fun a mA e => .avx .W64 .W128 (.palignr (.avx (.xmm a)) (.mem mA) e))
    (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
    (fun _ _ _ _ e _ h => encX_sseRM (e := e) 1 (.inr ⟨rfl, rfl⟩) rfl h)
    (fun d s _ i => palignr128 d s i) (fun h => absurd h (by decide))
    (fun k a mA e dat P => palignrM_instrEffect k a mA e dat P)
    (fun z a src imm => by simp only [memOpResult, zmmAt_zmmVec, setLegacy_zmmVec])

set_option linter.unusedVariables false in
theorem instrSimM_pblendwM : InstrSimForM Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr)
    (e : ConstExpr), i = .avx .W64 .W128 (.pblendw (.avx (.xmm a)) (.mem mA) e)) :=
  instrSimM_legMemRow (fun a mA e => .avx .W64 .W128 (.pblendw (.avx (.xmm a)) (.mem mA) e))
    (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
    (fun _ _ _ _ e _ h => encX_sseRM (e := e) 1 (.inr ⟨rfl, rfl⟩) rfl h)
    (fun d s _ i => pblendw128 d s i) (fun h => absurd h (by decide))
    (fun k a mA e dat P => pblendwM_instrEffect k a mA e dat P)
    (fun z a src imm => by simp only [memOpResult, zmmAt_zmmVec, setLegacy_zmmVec])

set_option linter.unusedVariables false in
theorem instrSimM_sha256rnds2M : InstrSimForM Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr)
    (e : ConstExpr), i = .avx .W64 .W128 (.sha256rnds2 (.avx (.xmm a)) (.mem mA))) :=
  instrSimM_legMemRow (fun a mA e => .avx .W64 .W128 (.sha256rnds2 (.avx (.xmm a)) (.mem mA)))
    (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))))
    (fun _ _ _ _ e _ h => encX_sseRM (e := e) 0 (.inl ⟨rfl, rfl⟩) rfl h)
    (fun d s x _ => sha256rnds2 d s x) (fun _ _ _ _ _ => rfl)
    (fun k a mA e dat P => sha256rnds2M_instrEffect k a mA e dat P)
    (fun z a src imm => by simp only [memOpResult, zmmAt_zmmVec, zmmAt_zmmVec_zero, setLegacy_zmmVec])

set_option linter.unusedVariables false in
theorem instrSimM_sha256msg1M : InstrSimForM Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr)
    (e : ConstExpr), i = .avx .W64 .W128 (.sha256msg1 (.avx (.xmm a)) (.mem mA))) :=
  instrSimM_legMemRow (fun a mA e => .avx .W64 .W128 (.sha256msg1 (.avx (.xmm a)) (.mem mA)))
    (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
    (fun _ _ _ _ e _ h => encX_sseRM (e := e) 0 (.inl ⟨rfl, rfl⟩) rfl h)
    (fun d s _ _ => sha256msg1 d s) (fun _ _ _ _ _ => rfl)
    (fun k a mA e dat P => sha256msg1M_instrEffect k a mA e dat P)
    (fun z a src imm => by simp only [memOpResult, zmmAt_zmmVec, setLegacy_zmmVec])

set_option linter.unusedVariables false in
theorem instrSimM_sha256msg2M : InstrSimForM Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr)
    (e : ConstExpr), i = .avx .W64 .W128 (.sha256msg2 (.avx (.xmm a)) (.mem mA))) :=
  instrSimM_legMemRow (fun a mA e => .avx .W64 .W128 (.sha256msg2 (.avx (.xmm a)) (.mem mA)))
    (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
    (fun _ _ _ _ e _ h => encX_sseRM (e := e) 0 (.inl ⟨rfl, rfl⟩) rfl h)
    (fun d s _ _ => sha256msg2 d s) (fun _ _ _ _ _ => rfl)
    (fun k a mA e dat P => sha256msg2M_instrEffect k a mA e dat P)
    (fun z a src imm => by simp only [memOpResult, zmmAt_zmmVec, setLegacy_zmmVec])

/-! ## The two batches -/

/-- Legacy `pshufb`, `palignr`, `pblendw` with an xmm destination and any address-size-64 memory
source. -/
def SseShufM (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr) (e : ConstExpr),
    i = .avx .W64 .W128 (.pshufb (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.palignr (.avx (.xmm a)) (.mem mA) e) ∨
    i = .avx .W64 .W128 (.pblendw (.avx (.xmm a)) (.mem mA) e)

/-- `sha256rnds2`, `sha256msg1`, `sha256msg2` with an xmm destination and any address-size-64
memory source. -/
def ShaM (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.sha256rnds2 (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.sha256msg1 (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.sha256msg2 (.avx (.xmm a)) (.mem mA))

theorem instrSimM_sseShufM : InstrSimForM Enc.encX SseShufM := by
  refine instrSimM_mono (fun i hi => ?_)
    (instrSimM_or instrSimM_pshufbM (instrSimM_or instrSimM_palignrM instrSimM_pblendwM))
  obtain ⟨a, mA, e, h | h | h⟩ := hi
  · exact .inl ⟨a, mA, e, h⟩
  · exact .inr (.inl ⟨a, mA, e, h⟩)
  · exact .inr (.inr ⟨a, mA, e, h⟩)

theorem instrSimM_shaM : InstrSimForM Enc.encX ShaM := by
  refine instrSimM_mono (fun i hi => ?_)
    (instrSimM_or instrSimM_sha256rnds2M (instrSimM_or instrSimM_sha256msg1M instrSimM_sha256msg2M))
  obtain ⟨a, mA, h | h | h⟩ := hi
  · exact .inl ⟨a, mA, .int64 0, h⟩
  · exact .inr (.inl ⟨a, mA, .int64 0, h⟩)
  · exact .inr (.inr ⟨a, mA, .int64 0, h⟩)

end KrakenRefinement.Manual
