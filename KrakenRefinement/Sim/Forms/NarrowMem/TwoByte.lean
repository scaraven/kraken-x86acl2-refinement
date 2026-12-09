import KrakenRefinement.Sim.Forms.NarrowMem.OperandIx
import KrakenRefinement.Model.Forms.NarrowMem.Movzx

/-!
# B4 `NarrowMem`: register operands and the two-byte (`0F op`) decode

* `enc_rr`: the bytes of a ModRM form with a register `rm` operand (mod = 11);
* `modrm_fields_any`: the decoded fields of a ModRM byte for any register numbers;
* `low8_okB`: the model's low-byte register read condition for a register in the `rm` field;
* `decode_two`: the fetch and decode of `[REX] 0F op ModRM [SIB]` up to `two_byte_opcode_execute`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Sim.NarrowMem

theorem flatten_map_singleton {α : Type} (l : List α) : (l.map fun b => [b]).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem enc_rr {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr} {bs : List UInt8}
    {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {w : Width} {r : Reg w}
    (hop : Enc.encodeAt L a h i = Enc.withModRM pre W rc (Enc.regMod r) opc [[]] >>=
      Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    ∃ rx, Enc.rex W (decide (8 ≤ rc.num)) false (decide (8 ≤ (Enc.regCode r).num))
        (rc.needRex || (Enc.regCode r).needRex) (rc.noRex || (Enc.regCode r).noRex) = some rx ∧
      bs = pre ++ rx ++ opc ++ [Enc.modrm 3 rc.num (Enc.regCode r).num] := by
  simp only [Enc.encode, hop, Enc.withModRM, Enc.regMod] at he
  cases hr : Enc.rex W (decide (8 ≤ rc.num)) false (decide (8 ≤ (Enc.regCode r).num))
      (rc.needRex || (Enc.regCode r).needRex) (rc.noRex || (Enc.regCode r).noRex) with
  | none => simp [hr] at he
  | some rx =>
    simp only [hr, Option.bind_eq_bind, Option.bind_some, List.nil_append] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · cases he
        obtain ⟨c, hc, hres⟩ := firstFit_mem hbs'
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.mem_singleton] at hc
        subst hc
        rw [resolve_eq, show Enc.lits (pre ++ rx ++ opc) ++ [Enc.Piece.lit (Enc.modrm 3 rc.num
          (Enc.regCode r).num)] = Enc.lits (pre ++ rx ++ opc ++ [Enc.modrm 3 rc.num
          (Enc.regCode r).num]) by simp [Enc.lits], mapM_lits] at hres
        simp only [Option.map_some, Option.some.injEq] at hres
        refine ⟨rx, rfl, ?_⟩
        rw [← hres, flatten_map_singleton]
      · simp at he
    · simp at he

theorem modrm_fields_any (md rg rm : Nat) (_hmd : md < 4) :
    _get_modr_m_mod (Enc.modrm md rg rm).toBitVec = BitVec.ofNat 2 md ∧
    _get_modr_m_reg (Enc.modrm md rg rm).toBitVec = BitVec.ofNat 3 rg ∧
    _get_modr_m_r_m (Enc.modrm md rg rm).toBitVec = BitVec.ofNat 3 rm := by
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Enc.modrm, _get_modr_m_mod, _get_modr_m_reg, _get_modr_m_r_m, Sail.BitVec.extractLsb,
      BitVec.extractLsb, BitVec.extractLsb'] <;> omega

/-- The model's condition for reading the low byte of register `r` in the ModRM `rm` field. -/
theorem low8_okB {v : BitVec 8} (r : Reg64) (hB : logbitp_bits 0 v = decide (8 ≤ Enc.regNum r))
    (hnd : decide (4 ≤ Enc.regNum r ∧ Enc.regNum r < 8) = true → v ≠ 0#8) :
    v ≠ 0#8 ∨ (BitVec.ofNat 4 (Enc.regNum r)).toNat < 4 := by
  by_cases h8 : 8 ≤ Enc.regNum r
  · left; rintro rfl
    rw [show logbitp_bits 0 (0#8) = false by decide] at hB
    simp [h8] at hB
  · by_cases h4 : 4 ≤ Enc.regNum r
    · exact Or.inl (hnd (by simp; omega))
    · right; simp; omega

variable [SailChoice]

/-- Fetch and decode of `rx ++ [0F, op] ++ ModRM (++ SIB)` (no legacy prefix; `rx` empty or one
REX byte): `s` SIB bytes of value `sb`, the prefix vector `pfOf 0F pn`. -/
theorem decode_two {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {rx : List UInt8} {op : UInt8} {bs : List UInt8}
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    (hbs : ∃ t, bs = [] ++ rx ++ [0x0F, op] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (s : Nat) (hp : ([] ++ rx ++ [0x0F, op]).length + 1 + s ≤ 15)
    (hc : ∀ j ≤ ([] ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s,
      Canonical (pc + BitVec.ofNat 64 j))
    (hmp : ∀ pn, two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec (pfOf 0x0F#8 pn))
      op.toBitVec = true)
    (hcr : (op.toBitVec == 32#8 || (op.toBitVec == 33#8 || (op.toBitVec == 34#8 ||
      op.toBitVec == 35#8))) = false) {modrm sb : BitVec 8}
    (hm : σ.mem[memKey (pc + BitVec.ofNat 64 ([] ++ rx ++ [(0x0F : UInt8), op]).length)]? =
      some modrm)
    (hs : (s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (([] ++ rx ++ [(0x0F : UInt8), op]).length + 1))]? =
          some sb))
    (M : Nat) (hM : M = ([] ++ rx ++ [(0x0F : UInt8), op]).length + 1 + s) :
    ∃ pn, (x86_fetch_decode_execute ()).run σ =
      (two_byte_opcode_execute .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 M).setWidth 48)
        (pfOf 0x0F#8 pn) (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op.toBitVec
          (pfOf 0x0F#8 pn)) (rxv rx) op.toBitVec modrm sb).run σ := by
  subst hM
  obtain ⟨t, rfl⟩ := hbs
  have hl : ([] ++ rx ++ [(0x0F : UInt8), op]).length = rx.length + 2 := by simp
  rw [hl] at hm hs hc hp ⊢
  have hb' : ∀ j (hj : j < rx.length + 2), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some ((rx ++ [(0x0F : UInt8), op])[j]'(by simp; omega)).toBitVec := fun j hj => by
    rw [hb j (by simp; omega)]
    congr 2
    rw [List.getElem_append_left (by simp; omega)]
    simp
  rcases hrx with rfl | ⟨y, rfl, hy1, hy2⟩
  · have hpre := pre_none_run h hrip (op := 0x0F#8) (by simpa using hb' 0 (by simp))
      (by decide) (by decide)
    have hf := fde_pre_plain_run h hrip 0 (by omega) (fun k hk => hc k (by simp at hk ⊢; omega))
      hpre (pfOf_num _ _) (pfOf_nxt _ _) (pfOf_adr _ _) (by decide) (by decide) (by decide)
    refine ⟨0#4, ?_⟩
    rw [hf, dispatch_0F]
    have h1 := hb' 1 (by simp)
    simp only [List.length_nil, Nat.zero_add] at hm hs hc hp ⊢
    rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · exact twobyte_modrm_run h hrip 1 (fun k hk => hc k (by omega)) (pfOf_adr _ _)
        (by simpa using h1) hm (hmp _) hcr hns _
    · exact twobyte_modrm_sib_run h hrip 1 (fun k hk => hc k (by omega)) (pfOf_adr _ _)
        (by simpa using h1) hm hsb (hmp _) hcr hys _
  · have hpre := pre_rex_run h hrip (op := 0x0F#8) (fun k hk => hc k (by simp; omega))
      (by simpa using hb' 0 (by simp)) (by simpa using hb' 1 (by simp)) hy1 hy2
      (by decide) (by decide)
    have hf := fde_pre_plain_run h hrip 1 (by omega) (fun k hk => hc k (by simp at hk ⊢; omega))
      hpre (pfOf_num _ _) (pfOf_nxt _ _) (pfOf_adr _ _) (by decide) (by decide) (by decide)
    refine ⟨1#4, ?_⟩
    rw [hf, dispatch_0F]
    have h2 := hb' 2 (by simp)
    simp only [List.length_singleton] at hm hs hc hp ⊢
    rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · exact twobyte_modrm_run h hrip 2 (fun k hk => hc k (by omega)) (pfOf_adr _ _)
        (by simpa using h2) hm (hmp _) hcr hns _
    · exact twobyte_modrm_sib_run h hrip 2 (fun k hk => hc k (by omega)) (pfOf_adr _ _)
        (by simpa using h2) hm hsb (hmp _) hcr hys _

end KrakenRefinement.Sim.NarrowMem
