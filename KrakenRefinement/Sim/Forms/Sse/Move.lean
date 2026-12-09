import KrakenRefinement.Sim.Forms.Sse.Decode
import KrakenRefinement.Sim.Forms.Sse.Post
import KrakenRefinement.Model.Forms.Sse.Move
import KrakenRefinement.Glue.EncTransfer

/-!
# E10 A-SSE: legacy SSE moves between xmm registers (EXTEND-ABC §1.3)

`movups`, `movaps`, `movdqu` and `movdqa` with an xmm destination and an xmm source, under
`Enc.encX`: the encoder emits the load opcode (`0F 10`, `0F 28`, `F3 0F 6F`, `66 0F 6F`) with the
destination in ModRM.reg, or with the hint's `swap` the store opcode (`0F 11`, `0F 29`,
`F3 0F 7F`, `66 0F 7F`) with the destination in ModRM.rm. Kraken (`setAvxLegacy`) and the model
(register type 1) both replace the low 128 bits of the destination with the low 128 bits of the
source and keep bits 128-511. The alignment checks of `movaps`/`movdqa` concern memory operands
only.

`instrSim_sseMovRow` is the proof for one row (one mnemonic, both opcodes); `instrSim_sseMovRR`
is the four rows together, for the predicate `SseMovRR`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Sse

/-! ## The forms -/

/-- `movups`, `movaps`, `movdqu` or `movdqa` from an xmm register to an xmm register (any
address size). -/
def SseMovRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm), i = .avx aw .W128 (.movups (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W128 (.movaps (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W128 (.movdqu (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W128 (.movdqa (.avx (.xmm a)) (.avx (.xmm b)))

/-- Kraken's effect of a legacy move between xmm registers: the low 128 bits of `a` become the
low 128 bits of `b`. -/
theorem sseMov_instrEffect [Host] (k : Nat) (aw : Width) (a b : RegMm) (op : AvxOperation .W128)
    (hop : op = .movups (.avx (.xmm a)) (.avx (.xmm b)) ∨
      op = .movaps (.avx (.xmm a)) (.avx (.xmm b)) ∨
      op = .movdqu (.avx (.xmm a)) (.avx (.xmm b)) ∨ op = .movdqa (.avx (.xmm a)) (.avx (.xmm b)))
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx aw .W128 op) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a ((dat.zmms.get512 a).replaceLow
        ((dat.zmms.get512 b).take 128)) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rcases hop with rfl | rfl | rfl | rfl <;> exact Iff.rfl

/-! ## Encoding -/

theorem mmIdx_eq (r : RegMm) : mmIdx r = Enc.mmNum r := by cases r <;> rfl

theorem vecNum_xmm {r : RegMm} {n : Nat} (h : Enc.vecNum (.xmm r) = some n) :
    n = Enc.mmNum r ∧ n < 16 := by
  simp only [Enc.vecNum] at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem enc_sseForms {L : Labels} {a : Int64} {pre : List UInt8} {opc : UInt8} {reg n : Nat}
    {bs : List UInt8}
    (he : Enc.sseForms pre opc reg (Enc.vecMod n) >>= Enc.firstFit L a = some bs) :
    ∃ rx, Enc.rex false (decide (8 ≤ reg)) false (decide (8 ≤ n)) false false = some rx ∧
      bs = pre ++ rx ++ [0x0f, opc, Enc.modrm 3 reg n] := by
  simp only [Enc.sseForms, Enc.withModRM, Enc.vecMod, Bool.or_false] at he
  cases hr : Enc.rex false (decide (8 ≤ reg)) false (decide (8 ≤ n)) false false with
  | none => simp [hr] at he
  | some rx =>
    simp only [hr, Option.bind_eq_bind, Option.bind_some, List.nil_append] at he
    obtain ⟨c, hc, hres⟩ := firstFit_mem he
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.mem_singleton] at hc
    subst hc
    rw [resolve_eq, show Enc.lits (pre ++ rx ++ [0x0f, opc]) ++ [Enc.Piece.lit (Enc.modrm 3 reg n)]
      = Enc.lits (pre ++ rx ++ [0x0f, opc, Enc.modrm 3 reg n]) by simp [Enc.lits], mapM_lits]
      at hres
    simp only [Option.map_some, Option.some.injEq] at hres
    exact ⟨rx, rfl, by rw [← hres, flatten_map_singleton]⟩

/-- The bytes of a legacy move between xmm registers `a` (destination) and `b`. -/
theorem enc_sseMove {L : Labels} {ad : Int64} {pre : List UInt8} {ld st : UInt8} {aw : Width}
    {h : Enc.Hint} {a b : RegMm} {bs : List UInt8}
    (he : Enc.sseMove pre ld st aw h (.avx (.xmm a)) (.avx (.xmm b)) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧ ∃ opc reg n rx,
      ((opc = ld ∧ reg = Enc.mmNum a ∧ n = Enc.mmNum b) ∨
        (opc = st ∧ reg = Enc.mmNum b ∧ n = Enc.mmNum a)) ∧
      Enc.rex false (decide (8 ≤ reg)) false (decide (8 ≤ n)) false false = some rx ∧
      bs = pre ++ rx ++ [0x0f, opc, Enc.modrm 3 reg n] := by
  simp only [Enc.sseMove] at he
  cases ha : Enc.vecNum (.xmm a) with
  | none => cases h.swap <;> simp [ha] at he
  | some na =>
    cases hb : Enc.vecNum (.xmm b) with
    | none => cases h.swap <;> simp [ha, hb] at he
    | some nb =>
      obtain ⟨rfl, ha'⟩ := vecNum_xmm ha
      obtain ⟨rfl, hb'⟩ := vecNum_xmm hb
      refine ⟨ha', hb', ?_⟩
      cases hs : h.swap
      · simp only [ha, hb, hs, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
          Option.bind_some] at he
        obtain ⟨rx, hrx, rfl⟩ := enc_sseForms he
        exact ⟨_, _, _, rx, .inl ⟨rfl, rfl, rfl⟩, hrx, rfl⟩
      · simp only [ha, hb, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at he
        obtain ⟨rx, hrx, rfl⟩ := enc_sseForms he
        exact ⟨_, _, _, rx, .inr ⟨rfl, rfl, rfl⟩, hrx, rfl⟩

/-! ## Register numbers in the model -/

theorem regIdx_vec {rex : BitVec 8} {k : BitVec 2} (n : Nat) (hn : n < 16)
    (h : logbitp_bits (BitVec.toNatInt k) rex = decide (8 ≤ n)) :
    reg_index (BitVec.ofNat 3 n) rex k = BitVec.ofNat 4 n := by
  unfold reg_index; rw [h]; clear h
  obtain ⟨m, rfl⟩ : ∃ m : Fin 16, m.val = n := ⟨⟨n, hn⟩, rfl⟩
  clear hn; revert m; decide

theorem take_eq_setWidth {n : Nat} (x : BitVec n) (m : Nat) : x.take m = x.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, hi]

theorem xmmMove_zmmVec [SailChoice] (σ : XState) (z : RegZmms) (a b : RegMm) (ha : Enc.mmNum a < 16)
    (hb : Enc.mmNum b < 16) (x : BitVec 64) :
    xmmMove σ (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) (BitVec.ofNat 4 (Enc.mmNum b)) x =
      { σ with regs := (σ.regs.insert .zmms (zmmVec (z.set512 a
        ((z.get512 a).replaceLow ((z.get512 b).take 128))))).insert .rip x } := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  have eb : (BitVec.ofNat 4 (Enc.mmNum b)).toNat = mmIdx b := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [xmmMove, zmmVec_set512, ← getElem_zmmVec, take_eq_setWidth, ea, eb]

/-- An `.avx` instruction's bytes under `encX` come from `avxForms`. -/
theorem encX_avx {L : Labels} {c : EncCtx Enc.encX.Hint} {aw : Width} {w : AvxWidth}
    {op : AvxOperation w} {bs : List UInt8}
    (h : Enc.encX.encode L c (.avx aw w op) = some bs) :
    Enc.avxForms aw c.hint op >>= Enc.firstFit L c.addr = some bs := by
  simp only [Enc.encX, Enc.encodeX, Enc.encodeAtX, Enc.isVexB, ↓reduceIte, Enc.encodeAtVex] at h
  split at h
  · rename_i bs' hbs'; split at h
    · cases h; exact hbs'
    · cases h
  · cases h

/-! ## One row: a mnemonic with its load and store opcode -/

/-- The simulation for one mnemonic `mk` with mandatory prefix `pre`, load opcode `ld` and store
opcode `st`, given the model's dispatch of both opcodes (`hdL`, `hdS`) to a load and a store
handler. -/
theorem instrSim_sseMovRow (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pre : List UInt8) (ld st : UInt8) (mp : BitVec 8)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.sseMove pre ld st aw h.1 d s)
    (hop : ∀ a b, mk (.avx (.xmm a)) (.avx (.xmm b)) = .movups (.avx (.xmm a)) (.avx (.xmm b)) ∨
      mk (.avx (.xmm a)) (.avx (.xmm b)) = .movaps (.avx (.xmm a)) (.avx (.xmm b)) ∨
      mk (.avx (.xmm a)) (.avx (.xmm b)) = .movdqu (.avx (.xmm a)) (.avx (.xmm b)) ∨
      mk (.avx (.xmm a)) (.avx (.xmm b)) = .movdqa (.avx (.xmm a)) (.avx (.xmm b)))
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hokL : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit ld.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp ld.toBitVec = true)
    (hokS : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit st.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp st.toBitVec = true)
    (hcrL : (ld.toBitVec == 32#8 || (ld.toBitVec == 33#8 || (ld.toBitVec == 34#8 ||
      ld.toBitVec == 35#8))) = false)
    (hcrS : (st.toBitVec == 32#8 || (st.toBitVec == 33#8 || (st.toBitVec == 34#8 ||
      st.toBitVec == 35#8))) = false)
    (hdL : ∀ [SailChoice] (σ : XState), UserMode64 σ → ∀ sr tr pf rex modrm,
      _get_prefixes_lck pf = 0 → ∃ f, (f = x86_movups_movupd_movdqu_op_en_rm ∨
        f = x86_movaps_movapd_op_en_rm ∨ f = x86_movdqa_to_xmm) ∧
      (two_byte_opcode_execute .Mode_64bit sr tr pf mp rex ld.toBitVec modrm 0#8).run σ =
        (f .Mode_64bit sr tr pf rex ld.toBitVec modrm 0#8).run σ)
    (hdS : ∀ [SailChoice] (σ : XState), UserMode64 σ → ∀ sr tr pf rex modrm,
      _get_prefixes_lck pf = 0 → ∃ f, (f = x86_movups_movupd_movdqu_op_en_mr ∨
        f = x86_movaps_movapd_op_en_mr ∨ f = x86_movdqa_from_xmm) ∧
      (two_byte_opcode_execute .Mode_64bit sr tr pf mp rex st.toBitVec modrm 0#8).run σ =
        (f .Mode_64bit sr tr pf rex st.toBitVec modrm 0#8).run σ) :
    InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
      i = .avx aw .W128 (mk (.avx (.xmm a)) (.avx (.xmm b)))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hb, opc, reg, n, rx, hsel, hrex, rfl⟩ := enc_sseMove hbs'
  obtain ⟨-, hR', -, hB', -, hrx⟩ := rex_rxv hrex
  rw [sseMov_instrEffect k aw a b _ (hop a b), ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  have hreg16 : reg < 16 := by rcases hsel with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> assumption
  have hn16 : n < 16 := by rcases hsel with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> assumption
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 reg n (by decide)
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hL : (pre ++ rx ++ [0x0f, opc, Enc.modrm 3 reg n]).length ≤ 15 := by simp; omega
  have hcan' : ∀ j ≤ (pre ++ rx ++ [0x0f, opc, Enc.modrm 3 reg n]).length,
      Canonical (s.pc.toBitVec + BitVec.ofNat 64 j) := hcan
  have hokO : ∀ n', compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit opc.toBitVec
      (pfPre pre n') = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp opc.toBitVec = true := by
    rcases hsel with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hokL
    · exact hokS
  have hcrO : (opc.toBitVec == 32#8 || (opc.toBitVec == 33#8 || (opc.toBitVec == 34#8 ||
      opc.toBitVec == 35#8))) = false := by
    rcases hsel with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hcrL
    · exact hcrS
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse hm hrip hpre hrx rfl hbytes hcan'
    (by rw [hmd3]) mp hokO hcrO
  have iR := regIdx_vec (k := 2#2) (rex := rxv rx) reg hreg16 hR'
  have iB := regIdx_vec (k := 0#2) (rex := rxv rx) n hn16 hB'
  obtain ⟨z', hz'⟩ : ∃ z', z' = s.data.zmms.set512 a ((s.data.zmms.get512 a).replaceLow
      ((s.data.zmms.get512 b).take 128)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s.pc.toBitVec +
      BitVec.ofNat 64 (pre ++ rx ++ [0x0f, opc, Enc.modrm 3 reg n]).length := ⟨_, rfl⟩
  have hpost : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (σ.regs.insert .zmms (zmmVec z')).insert .rip x } := by
    rw [hfde, hz', hx, ← xmmMove_zmmVec σ _ a b ha hb]
    rcases hsel with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨f, hf, hd⟩ := hdL σ hm _ _ pf (rxv rx) _ hlck
      rw [hd, sse_move_rm_run hm _ hL hcan' hadr hseg (by rw [hmd3]) hz _ f hf, hregf, hrmf,
        iR, iB]
    · obtain ⟨f, hf, hd⟩ := hdS σ hm _ _ pf (rxv rx) _ hlck
      rw [hd, sse_move_mr_run hm _ hL hcan' hadr hseg (by rw [hmd3]) hz _ f hf, hregf, hrmf,
        iR, iB]
  exact sim_zmm_rip hR hpost hQ rfl hz'.symm rfl rfl rfl (by
    rw [hx, hpc]; generalize (pre ++ rx ++ [0x0f, opc, Enc.modrm 3 reg n]).length = L; simp)
    hC.1

/-! ## The four rows -/

theorem instrSim_movupsRR : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.movups (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSim_sseMovRow .movups [] 0x10 0x11 0x00#8 (fun _ _ _ _ => rfl) (fun _ _ => .inl rfl)
    (.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (fun σ h _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x10 : UInt8).toBitVec = 0x10#8 from rfl, Model.Sse.dispatch_10,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)
    (fun σ h _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x11 : UInt8).toBitVec = 0x11#8 from rfl, Model.Sse.dispatch_11,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movapsRR : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.movaps (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSim_sseMovRow .movaps [] 0x28 0x29 0x00#8 (fun _ _ _ _ => rfl) (fun _ _ => .inr (.inl rfl))
    (.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (fun σ h _ _ _ _ _ hlck => ⟨_, .inr (.inl rfl), by
      rw [show (0x28 : UInt8).toBitVec = 0x28#8 from rfl, Model.Sse.dispatch_28,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)
    (fun σ h _ _ _ _ _ hlck => ⟨_, .inr (.inl rfl), by
      rw [show (0x29 : UInt8).toBitVec = 0x29#8 from rfl, Model.Sse.dispatch_29,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdquRR : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.movdqu (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSim_sseMovRow .movdqu [0xf3] 0x6f 0x7f 0xF3#8 (fun _ _ _ _ => rfl)
    (fun _ _ => .inr (.inr (.inl rfl))) (.inr (.inr rfl)) (by decide) (by decide) (by decide)
    (by decide)
    (fun σ h _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x6f : UInt8).toBitVec = 0x6F#8 from rfl, dispatch_F3_6F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)
    (fun σ h _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x7f : UInt8).toBitVec = 0x7F#8 from rfl, dispatch_F3_7F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdqaRR : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.movdqa (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSim_sseMovRow .movdqa [0x66] 0x6f 0x7f 0x66#8 (fun _ _ _ _ => rfl)
    (fun _ _ => .inr (.inr (.inr rfl))) (.inr (.inl rfl)) (by decide) (by decide) (by decide)
    (by decide)
    (fun σ h _ _ _ _ _ hlck => ⟨_, .inr (.inr rfl), by
      rw [show (0x6f : UInt8).toBitVec = 0x6F#8 from rfl, dispatch_66_6F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)
    (fun σ h _ _ _ _ _ hlck => ⟨_, .inr (.inr rfl), by
      rw [show (0x7f : UInt8).toBitVec = 0x7F#8 from rfl, dispatch_66_7F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

/-- The legacy SSE moves between xmm registers. -/
theorem instrSim_sseMovRR : InstrSimFor Enc.encX SseMovRR := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_movupsRR (instrSim_or
    instrSim_movapsRR (instrSim_or instrSim_movdquRR instrSim_movdqaRR)))
  obtain ⟨aw, a, b, h | h | h | h⟩ := hi
  · exact .inl ⟨aw, a, b, h⟩
  · exact .inr (.inl ⟨aw, a, b, h⟩)
  · exact .inr (.inr (.inl ⟨aw, a, b, h⟩))
  · exact .inr (.inr (.inr ⟨aw, a, b, h⟩))

end KrakenRefinement.Sim.Sse
