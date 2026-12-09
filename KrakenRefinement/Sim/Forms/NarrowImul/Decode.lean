import KrakenRefinement.Sim.Forms.NarrowMul.Sim
import KrakenRefinement.Sim.Forms.NarrowRI.RI
import KrakenRefinement.Model.Forms.Sse.Decode
import KrakenRefinement.Model.Forms.NarrowImul.Exec

/-!
# Stage S6 (`NarrowImul`): encoder shapes, decode and Kraken's step of `imul` at width 16

* `ImulRR16`: `imul d, r` (`66 [REX] 0F AF /r`); `ImulRI16`: `imul d, r, imm` and its
  two-operand spelling `imul r, imm` (`66 [REX] 6B /r ib`, `66 [REX] 69 /r iw`), `d`, `r` any
  16-bit registers.
* `enc_imul16_rr`, `enc_imul16_ri`: the encoder's bytes, for every hint.
* `decode_66_0f`: the fetch and decode of `66 [REX] 0F op ModRM` (mod = 11) up to
  `two_byte_opcode_execute`, with the operand-size prefix recorded in the prefix vector.
* `rri_decode`: the fetch and decode of `pre [REX] op ModRM(3, rg, rm) T` (`T` the immediate)
  up to `one_byte_opcode_execute`, with both ModRM registers named (E8's `rr_decode` with a tail).
* `imulRR16_instrEffect`, `imulRI16_instrEffect`: Kraken's step, for every value of the undefined
  SF ZF AF PF.
-/

open Kraken (Labels)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.NopAlign KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Narrow

namespace KrakenRefinement.Sim.NarrowImul

/-- `imul d, r` on two 16-bit registers. -/
def ImulRR16 (i : Instr) : Prop :=
  ∃ (aw : Width) (d r : Reg .W16), i = .regular aw .W16 (.imul none (.reg d) (.regOrMem (.reg r)))

/-- `imul d, r, imm` on 16-bit registers, and its two-operand spelling `imul r, imm` (`od = none`,
the destination is the source). -/
def ImulRI16 (i : Instr) : Prop :=
  ∃ (aw : Width) (od : Option (RegOrMem .W16)) (d r : Reg .W16) (e : ConstExpr),
    (od = some (.reg d) ∨ (od = none ∧ d = r)) ∧ i = .regular aw .W16 (.imul od (.reg r) (.imm e))

/-! ## Kraken -/

section Kraken
variable [Host]

theorem imulRR16_instrEffect (k : Nat) (aw : Width) (d r : Reg .W16) (dat : MachineData)
    (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W16 (.imul none (.reg d) (.regOrMem (.reg r)))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
          regs := dat.regs.set d (dat.regs.get d * dat.regs.get r)
          status :=
            { cf := (dat.regs.get d * dat.regs.get r).signed !=
                      (dat.regs.get d).signed * (dat.regs.get r).signed
              pf := pf, af := af, zf := zf, sf := sf
              of := (dat.regs.get d * dat.regs.get r).signed !=
                      (dat.regs.get d).signed * (dat.regs.get r).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ :=
  Iff.rfl

theorem imulRI16_instrEffect (k : Nat) (aw : Width) (od : Option (RegOrMem .W16))
    (d r : Reg .W16) (e : ConstExpr) (hd : od = some (.reg d) ∨ (od = none ∧ d = r))
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular aw .W16 (.imul od (.reg r) (.imm e))) dat).All P ↔
    ∀ sf zf af pf : Bool, P ⟨{ dat with
          regs := dat.regs.set d (dat.regs.get r * immK k 16 e)
          status :=
            { cf := (dat.regs.get r * immK k 16 e).signed !=
                      (dat.regs.get r).signed * (immK k 16 e).signed
              pf := pf, af := af, zf := zf, sf := sf
              of := (dat.regs.get r * immK k 16 e).signed !=
                      (dat.regs.get r).signed * (immK k 16 e).signed } },
       Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ := by
  rcases hd with rfl | ⟨rfl, rfl⟩ <;> exact Iff.rfl

end Kraken

/-! ## Encoder -/

/-- The REX byte (or none) for registers `rg` (ModRM `reg`) and `rm` (ModRM `rm`), no REX.W. -/
abbrev rexRR {w : Width} (rg rm : Reg w) : Option (List UInt8) :=
  Enc.rex false (decide (8 ≤ (Enc.regCode rg).num)) false (decide (8 ≤ (Enc.regCode rm).num))
    ((Enc.regCode rg).needRex || (Enc.regCode rm).needRex)
    ((Enc.regCode rg).noRex || (Enc.regCode rm).noRex)

theorem enc_imul16_rr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {d r : Reg .W16} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw .W16 (.imul none (.reg d) (.regOrMem (.reg r)))) =
      some bs) :
    ∃ rx, rexRR d r = some rx ∧
      bs = [0x66] ++ rx ++ [0x0F, 0xAF] ++ [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num] :=
  enc_rr (by simp [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.opsz, Enc.rmMod]) he

theorem withModRM_rr (pre : List UInt8) {w : Width} (rg rm : Reg w) (opc : List UInt8)
    (tails : List (List Enc.Piece)) {rx : List UInt8} (hrx : rexRR rg rm = some rx) :
    Enc.withModRM pre false (Enc.regCode rg) (Enc.regMod rm) opc tails =
      some (tails.map fun t => Enc.lits (pre ++ rx ++ opc ++
        [Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num]) ++ t) := by
  simp only [rexRR] at hrx
  simp only [Enc.withModRM, Enc.regMod, hrx, Option.bind_eq_bind,
    Option.bind_some, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Option.some.injEq]
  apply List.map_congr_left
  intro t _
  simp [Enc.lits]

/-- The bytes of `imul d, r, imm` at width 16: the sign-extended byte (`6B`) or the word (`69`). -/
def RIShape16 (L : Labels) (a : Int64) (d r : Reg .W16) (e : ConstExpr) (bs : List UInt8) : Prop :=
  ∃ rx, rexRR d r = some rx ∧
    ((bs = [0x66] ++ rx ++ [0x6B, Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num] ++
        Enc.leBytes (immV L a bs e) 1 ∧
      (Enc.inS 8 (immV L a bs e) || (2 ^ 16 - 128 ≤ immV L a bs e && immV L a bs e < 2 ^ 16)) =
        true) ∨
     (bs = [0x66] ++ rx ++ [0x69, Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num] ++
        Enc.leBytes (immV L a bs e) 2 ∧ Enc.inSU 16 (immV L a bs e) = true))

theorem enc_imul16_ri {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {aw : Width}
    {od : Option (RegOrMem .W16)} {d r : Reg .W16} {e : ConstExpr} {bs : List UInt8}
    (hd : od = some (.reg d) ∨ (od = none ∧ d = r))
    (he : Enc.encode L a n h (.regular aw .W16 (.imul od (.reg r) (.imm e))) = some bs) :
    RIShape16 L a d r e bs := by
  obtain ⟨rx, hrx⟩ : ∃ rx, rexRR d r = some rx := by
    unfold rexRR Enc.rex
    split
    · split
      · rename_i h1 h2
        exfalso
        cases d; cases r; simp [Enc.regCode] at h2
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hforms : Enc.operationForms aw h (.imul od (.reg r) (.imm e)) =
      Enc.immChoice h.imm
        (some [Enc.lits ([0x66] ++ rx ++ [0x6B] ++
          [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num]) ++ [Enc.immS8 .W16 e]])
        (some [Enc.lits ([0x66] ++ rx ++ [0x69] ++
          [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num]) ++ [Enc.immFull .W16 e]]) := by
    rcases hd with rfl | ⟨rfl, rfl⟩ <;>
      simp [Enc.operationForms, Enc.imulOp, Enc.opsz, Enc.rmMod, withModRM_rr _ _ _ _ _ hrx]
  obtain ⟨cs, hcs, hmem⟩ : ∃ cs, Enc.operationForms aw h (.imul od (.reg r) (.imm e)) = some cs ∧
      ∀ c ∈ cs, c = Enc.lits ([0x66] ++ rx ++ [0x6B] ++
          [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num]) ++ [Enc.immS8 .W16 e] ∨
        c = Enc.lits ([0x66] ++ rx ++ [0x69] ++
          [Enc.modrm 3 (Enc.regCode d).num (Enc.regCode r).num]) ++ [Enc.immFull .W16 e] := by
    rw [hforms]
    cases h.imm <;> simp [Enc.immChoice]
  have henc : Enc.encodeAt L a h (.regular aw .W16 (.imul od (.reg r) (.imm e))) =
      Enc.operationForms aw h (.imul od (.reg r) (.imm e)) >>= Enc.firstFit L a := rfl
  refine ⟨rx, hrx, ?_⟩
  simp only [Enc.encode, henc, hcs, Option.bind_eq_bind, Option.bind_some] at he
  split at he
  · rename_i bs' hff
    split at he
    · cases he
      obtain ⟨c, hc, hres⟩ := firstFit_mem hff
      rcases hmem c hc with rfl | rfl
      · obtain ⟨hb, hok⟩ := resolve_imm hres
        refine .inl ⟨by simpa using hb, ?_⟩
        simpa [Width.bits, show (Width.W16 != Width.W64) = true from rfl] using hok
      · obtain ⟨hb, hok⟩ := resolve_imm hres
        exact .inr ⟨by simpa using hb, hok⟩
    · cases he
  · cases he

/-! ## Decode -/

variable [SailChoice]

/-- Fetch and decode of `66 [REX] 0F op ModRM` with mod = 11. -/
theorem decode_66_0f {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {rx : List UInt8} {op mb : UInt8} {bs : List UInt8}
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : bs = [0x66] ++ rx ++ [0x0F, op, mb])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hmod : _get_modr_m_mod mb.toBitVec = 3#2)
    (hmp : ∀ n, two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec (pf66 0x0F#8 n))
      op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) :
    ∃ (pf : BitVec 52) (mp : BitVec 8), _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧
      _get_prefixes_seg pf = 0 ∧ _get_prefixes_opr pf = 0x66#8 ∧
      (x86_fetch_decode_execute ()).run σ =
        (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf mp (rxv rx) op.toBitVec mb.toBitVec
          0#8).run σ := by
  subst hbs
  have hb' : ∀ j (hj : j < ([0x66] ++ rx ++ [0x0F, op, mb]).length) (v : UInt8),
      ([0x66] ++ rx ++ [(0x0F : UInt8), op, mb])[j] = v →
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some v.toBitVec := fun j hj v hv => by
    rw [hb j hj, hv]
  rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hp := pre1_run hm hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (by simpa using hb' 0 (by simp) 0x66 rfl) (by simpa using hb' 1 (by simp) 0x0F rfl)
      (by decide) (by decide)
    exact ⟨_, _, pf66_lck _ _, pf66_adr _ _, pf66_seg _ _, pf66_opr _ _,
      sse_decode_rr hm hrip 1 (by decide) (fun k hk => hc k (by simp; omega)) hp (pf66_num _ _)
        (pf66_nxt _ _) (pf66_adr _ _) (hb' 2 (by simp) op rfl) (hb' 3 (by simp) mb rfl)
        (hmp _) hcr hmod⟩
  · have hp := pre_66_rex_run hm hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (by simpa using hb' 0 (by simp) 0x66 rfl) (hb' 1 (by simp) y rfl)
      (hb' 2 (by simp) 0x0F rfl) hy1 hy2 (by decide) (by decide)
    exact ⟨_, _, pf66_lck _ _, pf66_adr _ _, pf66_seg _ _, pf66_opr _ _,
      sse_decode_rr hm hrip 2 (by decide) (fun k hk => hc k (by simp; omega)) hp (pf66_num _ _)
        (pf66_nxt _ _) (pf66_adr _ _) (hb' 3 (by simp) op rfl) (hb' 4 (by simp) mb rfl)
        (hmp _) hcr hmod⟩

/-- Fetch and decode of `pre REX opc ModRM(3, rg, rm) T` (`T` the immediate bytes): the model
reaches `one_byte_opcode_execute` after `pre REX opc ModRM`, and its two register numbers name
`rg` (the `reg` field) and `rm`. -/
theorem rri_decode {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} (hw : Narrow w) (rg rm : Reg w) {opc : UInt8}
    (hfa : OpFacts opc) {rx bs T : List UInt8} (hrex : rexRR rg rm = some rx)
    (hbs : bs = (Enc.opsz w).1 ++ rx ++
      [opc, Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num] ++ T)
    (hT : T.length ≤ 2)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 ((Enc.opsz w).1.length + rx.length + 2)).setWidth 48) pf (rxv rx)
        opc.toBitVec (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = false ∧
      _get_modr_m_mod (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec = 3#2 ∧
      NCorr w rg (reg_index (_get_modr_m_reg
        (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec) (rxv rx) 2#2) (rxv rx) ∧
      NCorr w rm (reg_index (_get_modr_m_r_m
        (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec) (rxv rx) 0#2) (rxv rx) ∧
      bs.length = (Enc.opsz w).1.length + rx.length + 2 + T.length ∧
      (Enc.opsz w).1.length + rx.length + 2 + T.length ≤ 15 := by
  simp only [rexRR] at hrex
  obtain ⟨hW, hR, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨hmod, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regCode rg).num (Enc.regCode rm).num
    (by decide)
  have hpre : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
    rcases hw with rfl | rfl <;> simp [Enc.opsz]
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> simp [h]
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : bs.length = (Enc.opsz w).1.length + rx.length + 2 + T.length := by
    subst hbs; simp; omega
  have hns : x86_decode_sib_p (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec
      false = false := by
    simp [x86_decode_sib_p, hmod]
  have hmb := bytes_getD hbytes ((Enc.opsz w).1 ++ rx ++ [opc]).length (by simp; omega)
  have e : bs = (Enc.opsz w).1 ++ rx ++
      opc :: (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num :: T) := by
    rw [hbs]; simp
  rw [e] at hmb
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := (Enc.opsz w).1) hpre hrx
    ⟨_, e⟩ hbytes 0 (by simp; omega) (fun j hj => hcan j (by simp at hj; omega)) hfa.code
    hfa.nrex hfa.vex hfa.evex hfa.mp (by simpa [List.getElem?_append_right] using hmb)
    (.inl ⟨rfl, hns, rfl⟩) ((Enc.opsz w).1.length + rx.length + 2) (by simp; omega)
  refine ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, ?_, ?_, hl, by omega⟩
  · rw [hreg]
    exact ncorr_enc hw rg (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hR)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  · rw [hrm]
    exact ncorr_enc hw rm (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))

end KrakenRefinement.Sim.NarrowImul
