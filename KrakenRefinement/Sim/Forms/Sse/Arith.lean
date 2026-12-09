import KrakenRefinement.Sim.Forms.Sse.Move
import KrakenRefinement.Model.Forms.Sse.Arith
import KrakenRefinement.Sim.Forms.NarrowRI.Enc

/-!
# E14 A-SSE: legacy SSE `paddd` and `pshufd` between xmm registers (EXTEND-ABC §1.3, A-15)

`paddd xmm, xmm` (`66 0F FE /r`) and `pshufd xmm, xmm, imm8` (`66 0F 70 /r ib`) under
`Enc.encX`, the destination in ModRM.reg and the source in ModRM.rm, every register below 16,
every address-size tag and, for `pshufd`, every immediate expression the encoder admits.
Kraken (`Sem:970-981`) and the model (`Model/Forms/Sse/Arith.lean`) both replace the low 128
bits of the destination and keep bits 128-511:
* `paddd`: Kraken's `packedBinOp 32 (· + ·) dst src`, the model's `simd_add_spec` (equal by
  `simd_add_spec_packed`, same operand order);
* `pshufd`: Kraken's `src.shuffleDwords (imm.take 8)`, the model's `pshufd src ib` with `ib`
  the encoded immediate byte (equal by `pshufd_eq`).

The alignment checks of `paddd`/`pshufd` concern memory sources only.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Sse

/-! ## The forms -/

/-- `paddd` from an xmm register to an xmm register (any address size). -/
def SsePadddRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm), i = .avx aw .W128 (.paddd (.avx (.xmm a)) (.avx (.xmm b)))

/-- `pshufd` from an xmm register to an xmm register with an immediate (any address size). -/
def SsePshufdRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm) (e : ConstExpr),
    i = .avx aw .W128 (.pshufd (.avx (.xmm a)) (.avx (.xmm b)) e)

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (aw : Width) (a b : RegMm) (e : ConstExpr) (dat : MachineData)
  (P : MachineState → Prop)

theorem paddd_instrEffect :
    (instrEffect k (.avx aw .W128 (.paddd (.avx (.xmm a)) (.avx (.xmm b)))) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a ((dat.zmms.get512 a).replaceLow
        (BitVec.packedBinOp 32 (· + ·) ((dat.zmms.get512 a).take 128)
          ((dat.zmms.get512 b).take 128))) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

/-- The immediate byte Kraken's `pshufd` reads (`Sem:980`). -/
abbrev immByte (e : ConstExpr) : BitVec 8 :=
  (e.interp! ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩).toBitVec.take 8

theorem pshufd_instrEffect :
    (instrEffect k (.avx aw .W128 (.pshufd (.avx (.xmm a)) (.avx (.xmm b)) e)) dat).All P ↔
    P ⟨{ dat with zmms := dat.zmms.set512 a ((dat.zmms.get512 a).replaceLow
        (((dat.zmms.get512 b).take 128).shuffleDwords (immByte k e))) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := Iff.rfl

end Kraken

/-! ## Encoding -/

/-- The bytes of `paddd xmm[a], xmm[b]`. -/
theorem enc_padddRR {L : Labels} {ad : Int64} {aw : Width} {h : Enc.HintX} {a b : RegMm}
    {bs : List UInt8}
    (he : Enc.avxForms aw h (AvxOperation.paddd (w := .W128) (.avx (.xmm a)) (.avx (.xmm b))) >>=
      Enc.firstFit L ad = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) false (decide (8 ≤ Enc.mmNum b)) false false =
        some rx ∧ bs = [0x66] ++ rx ++ [0x0f, 0xfe, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)] := by
  simp only [Enc.avxForms, Enc.vecRmMod] at he
  cases ha : Enc.vecNum (.xmm a) with
  | none => simp [ha] at he
  | some na =>
    cases hb : Enc.vecNum (.xmm b) with
    | none => simp [ha, hb] at he
    | some nb =>
      obtain ⟨rfl, ha'⟩ := vecNum_xmm ha
      obtain ⟨rfl, hb'⟩ := vecNum_xmm hb
      simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at he
      obtain ⟨rx, hrx, rfl⟩ := enc_sseForms he
      exact ⟨ha', hb', rx, hrx, rfl⟩

/-- The bytes of `pshufd xmm[a], xmm[b], e`: the immediate byte is `e`'s value over the
instruction's range. -/
theorem enc_pshufdRR {L : Labels} {ad : Int64} {aw : Width} {h : Enc.HintX} {a b : RegMm}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.avxForms aw h (AvxOperation.pshufd (w := .W128) (.avx (.xmm a)) (.avx (.xmm b)) e) >>=
      Enc.firstFit L ad = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) false (decide (8 ≤ Enc.mmNum b)) false false =
        some rx ∧ bs = [0x66] ++ rx ++ [0x0f, 0x70, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)] ++
          Enc.leBytes (Narrow.immV L ad bs e) 1 := by
  simp only [Enc.avxForms, Enc.vecRmMod] at he
  cases ha : Enc.vecNum (.xmm a) with
  | none => simp [ha] at he
  | some na =>
    cases hb : Enc.vecNum (.xmm b) with
    | none => simp [ha, hb] at he
    | some nb =>
      obtain ⟨rfl, ha'⟩ := vecNum_xmm ha
      obtain ⟨rfl, hb'⟩ := vecNum_xmm hb
      simp only [ha, hb, Option.bind_eq_bind, Option.bind_some, Enc.sseForms, Enc.withModRM,
        Enc.vecMod, Bool.or_false] at he
      cases hr : Enc.rex false (decide (8 ≤ Enc.mmNum a)) false (decide (8 ≤ Enc.mmNum b)) false
          false with
      | none => simp [hr] at he
      | some rx =>
        simp only [hr, Option.bind_some, List.nil_append] at he
        obtain ⟨c, hc, hres⟩ := firstFit_mem he
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.mem_singleton] at hc
        subst hc
        rw [show Enc.lits ([0x66] ++ rx ++ [0x0f, 0x70]) ++
            [Enc.Piece.lit (Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b))] ++ [Enc.imm8 e] =
            Enc.lits ([0x66] ++ rx ++ [0x0f, 0x70, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)]) ++
              [Enc.imm8 e] by simp [Enc.lits]] at hres
        exact ⟨ha', hb', rx, rfl, (Narrow.resolve_imm hres).1⟩

/-! ## The model's post-state in Kraken's terms -/

theorem xmmSet_zmmVec [SailChoice] (σ : XState) (z : RegZmms) (a : RegMm) (ha : Enc.mmNum a < 16)
    (v : BitVec 128) (x : BitVec 64) :
    xmmSet σ (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) v x =
      { σ with regs := (σ.regs.insert .zmms (zmmVec (z.set512 a
        ((z.get512 a).replaceLow v)))).insert .rip x } := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [xmmSet, zmmVec_set512, ← getElem_zmmVec, ea]

theorem zmmVec_xmm (z : RegZmms) (b : RegMm) (hb : Enc.mmNum b < 16) :
    ((zmmVec z)[(BitVec.ofNat 4 (Enc.mmNum b)).toNat]'(by omega)).setWidth 128 =
      (z.get512 b).take 128 := by
  have eb : (BitVec.ofNat 4 (Enc.mmNum b)).toNat = mmIdx b := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [eb, ← getElem_zmmVec, take_eq_setWidth]

/-! ## The simulations -/

theorem instrSim_padddRR : InstrSimFor Enc.encX SsePadddRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hb, rx, hrex, rfl⟩ := enc_padddRR (encX_avx hbs)
  obtain ⟨-, hR', -, hB', -, hrx⟩ := rex_rxv hrex
  rw [paddd_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 (Enc.mmNum a) (Enc.mmNum b) (by decide)
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hL : ([0x66] ++ rx ++ [0x0f, 0xfe, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)]).length ≤
      15 := by simp; omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ :=
    decode_sse hm hrip (.inr (.inl rfl)) hrx rfl hbytes hcan
    (by rw [hmd3]) 0x66#8 (by decide) (by decide)
  have iR := regIdx_vec (k := 2#2) (rex := rxv rx) _ ha hR'
  have iB := regIdx_vec (k := 0#2) (rex := rxv rx) _ hb hB'
  obtain ⟨z', hz'⟩ : ∃ z', z' = s.data.zmms.set512 a ((s.data.zmms.get512 a).replaceLow
      (BitVec.packedBinOp 32 (· + ·) ((s.data.zmms.get512 a).take 128)
        ((s.data.zmms.get512 b).take 128))) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s.pc.toBitVec + BitVec.ofNat 64
      ([0x66] ++ rx ++ [0x0f, 0xfe, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)]).length := ⟨_, rfl⟩
  have hpost : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (σ.regs.insert .zmms (zmmVec z')).insert .rip x } := by
    rw [hfde, show (0xfe : UInt8).toBitVec = 0xFE#8 from rfl, dispatch_66_FE,
      legacy_run hm _ (by decide) _ (by decide) hlck,
      paddd_rr_run hm _ hL hcan hadr hseg (by rw [hmd3]) hz]
    simp only [hregf, hrmf, iR, iB, zmmVec_xmm _ _ ha, zmmVec_xmm _ _ hb, xmmSet_zmmVec σ _ a ha,
      hz', hx]
  exact sim_zmm_rip hR hpost hQ rfl hz'.symm rfl rfl rfl (by
    rw [hx, hpc]; generalize ([0x66] ++ rx ++ [0x0f, 0xfe, Enc.modrm 3 (Enc.mmNum a)
      (Enc.mmNum b)]).length = L; simp)
    hC.1

theorem ofInt8_toInt_take (x : BitVec 64) : BitVec.ofInt 8 x.toInt = x.take 8 := by
  rw [take_eq_setWidth]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem instrSim_pshufdRR : InstrSimFor Enc.encX SsePshufdRR := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hb, rx, hrex, hbs'⟩ := enc_pshufdRR (encX_avx hbs)
  generalize hvv : Narrow.immV _ _ bs e = v at hbs'
  obtain ⟨-, hR', -, hB', -, hrx⟩ := rex_rxv hrex
  rw [pshufd_instrEffect, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 (Enc.mmNum a) (Enc.mmNum b) (by decide)
  have hrl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  obtain ⟨H, hH⟩ :
      ∃ H, H = [0x66] ++ rx ++ [0x0f, 0x70, Enc.modrm 3 (Enc.mmNum a) (Enc.mmNum b)] := ⟨_, rfl⟩
  rw [← hH] at hbs'
  have hHl : H.length = rx.length + 4 := by rw [hH]; simp
  have hbl : bs.length = H.length + 1 := by rw [hbs']; simp [Enc.leBytes]
  have hL : H.length + 1 ≤ 15 := by omega
  have hbH : ∀ j (hj : j < H.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (H[j]).toBitVec := fun j hj => by
    rw [hbytes j (by omega)]; congr 2; simp only [hbs']; exact List.getElem_append_left hj
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 H.length)]? =
      some (BitVec.ofInt 8 v) := by
    rw [hbytes H.length (by omega), ← leBytes_one]
    congr 2
    simp [hbs', Enc.leBytes]
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse hm hrip (.inr (.inl rfl)) hrx hH hbH
    (fun j hj => hcan j (by omega)) (by rw [hmd3]) 0x66#8 (by decide) (by decide)
  have iR := regIdx_vec (k := 2#2) (rex := rxv rx) _ ha hR'
  have iB := regIdx_vec (k := 0#2) (rex := rxv rx) _ hb hB'
  have himm : BitVec.ofInt 8 v = immByte k e := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  obtain ⟨z', hz'⟩ : ∃ z', z' = s.data.zmms.set512 a ((s.data.zmms.get512 a).replaceLow
      (((s.data.zmms.get512 b).take 128).shuffleDwords (immByte k e))) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s.pc.toBitVec + BitVec.ofNat 64 (H.length + 1) := ⟨_, rfl⟩
  have hpost : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (σ.regs.insert .zmms (zmmVec z')).insert .rip x } := by
    rw [hfde, show (0x70 : UInt8).toBitVec = 0x70#8 from rfl, dispatch_66_70,
      legacy_run hm _ (by decide) _ (by decide) hlck,
      pshufd_rr_run hm hrip H.length hL (fun j hj => hcan j (by omega)) hadr hseg
        (by rw [hmd3]) hib hz]
    simp only [hH, hregf, hrmf, iR, iB, zmmVec_xmm _ _ hb, xmmSet_zmmVec σ _ a ha, himm]
    simp only [← hH, hz', hx]
  exact sim_zmm_rip hR hpost hQ rfl hz'.symm rfl rfl rfl (by
    rw [hx, hpc, ← hbl]; generalize bs.length = L; simp)
    hC.1

/-- `paddd` or `pshufd` between xmm registers. -/
def SseArithRR (i : Instr) : Prop := SsePadddRR i ∨ SsePshufdRR i

theorem instrSim_sseArithRR : InstrSimFor Enc.encX SseArithRR :=
  instrSim_or instrSim_padddRR instrSim_pshufdRR

end KrakenRefinement.Sim.Sse
