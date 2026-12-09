import KrakenRefinement.Sim.Forms.Vex.Decode
import KrakenRefinement.Model.Forms.Vex.DecodeMem

/-!
# Fetch and decode of the encoder's VEX instructions with a memory operand, model side

`decode_vex_m`: for the bytes `Enc.vexPrefix … ++ [opc] ++ ModRM (++ SIB) ++ …` (no legacy
prefix), the model's fetch and decode reaches the map's executor with a prefix vector whose
decoded fields are the encoder's parameters, for a ModRM byte with (`s = 1`) or without (`s = 0`)
a SIB byte, so for every `mod`. The bytes after the SIB byte (the displacement) are read by the
handler. `decode_vex` (E12) is the register case.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex

namespace KrakenRefinement.Sim.Vex

variable [SailChoice]

theorem decode_vex_m {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {vex3 r x b : Bool} {map : Nat}
    (hmap : map = 1 ∨ map = 2) {w : Bool} {vvvv : Nat} {l : Bool} {pp : Nat} (hv : vvvv < 16)
    (hp : pp < 4) {opc : UInt8} {bs : List UInt8}
    (hbs : ∃ t, bs = Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc0 : ∀ j ≤ (Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length,
      Canonical (pc + BitVec.ofNat 64 j))
    (hop : opc.toBitVec ≠ 0x77#8) :
    ∃ pf vp d, _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ _get_prefixes_lck pf = 0 ∧
      d.Holds vp ∧ DecOf d r x b w vvvv l pp ∧
      ∀ (s : Nat), (∀ j ≤ (Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length + 1 + s,
        Canonical (pc + BitVec.ofNat 64 j)) → ∀ {modrm sb : BitVec 8},
      σ.mem[memKey (pc + BitVec.ofNat 64
        (Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length)]? = some modrm →
      ((s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
        (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
          σ.mem[memKey (pc + BitVec.ofNat 64
            ((Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length + 1))]? = some sb)) →
      (x86_fetch_decode_execute ()).run σ =
        ((if map = 1 then vex_0f_execute else vex_0f38_execute) .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64
            ((Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length + 1 + s)).setWidth 48)
          pf 0#8 vp opc.toBitVec modrm sb).run σ := by
  obtain ⟨t, rfl⟩ := hbs
  have hmp : ∀ vp, vex_opcode_modr_m_p vp opc.toBitVec = true := fun vp => by
    simp [vex_opcode_modr_m_p, hop]
  generalize hP : Enc.vexPrefix vex3 r x b map w vvvv l pp = P at hb hc0 ⊢
  rw [vexPrefix_eq] at hP
  split at hP
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
    subst hP
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hb hc0 ⊢
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := vex2b_fields r l vvvv pp hv hp
    have hpre := pre_none_run h hrip (op := 0xC5#8) (by simpa using hb 0 (by simp)) (by decide)
      (by decide)
    have hfde := fde_vex_run h hrip 0 (by omega) (fun k hk => hc0 k (by omega)) hpre
      (pfOf_num _ _) (pfOf_nxt _ _) (by decide) (b1 := (vex2b r vvvv l pp).toBitVec)
      (by simpa using hb 1 (by simp))
    refine ⟨pfOf 0xC5#8 0#4, _, _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec2_holds _,
      ⟨f1, f2, f3, f4, f5, f6, f7⟩, ?_⟩
    intro s hc modrm sb hm hs
    rw [hfde]
    rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · exact vex2_decode_run h hrip 2 (fun k hk => hc k (by omega))
        (pfOf_lck 0xC5#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _)
        (b1 := (vex2b r vvvv l pp).toBitVec)
        (by simpa using hb 2 (by simp)) hm (hmp _) hns (pc.setWidth 48)
    · exact vex2_decode_sib_run h hrip 2 (fun k hk => hc k (by omega))
        (pfOf_lck 0xC5#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _)
        (b1 := (vex2b r vvvv l pp).toBitVec)
        (by simpa using hb 2 (by simp)) hm hsb (hmp _) hys (pc.setWidth 48)
  · subst hP
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hb hc0 ⊢
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := vex3b_fields r x b w l map vvvv pp hmap hv hp
    have hpre := pre_none_run h hrip (op := 0xC4#8) (by simpa using hb 0 (by simp)) (by decide)
      (by decide)
    have hfde := fde_vex_run h hrip 0 (by omega) (fun k hk => hc0 k (by omega)) hpre
      (pfOf_num _ _) (pfOf_nxt _ _) (by decide) (b1 := (vex3b1 r x b map).toBitVec)
      (by simpa using hb 1 (by simp))
    have hm3 : _get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 1#5 ∨
        _get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 2#5 := by
      rw [g0]; rcases hmap with rfl | rfl <;> simp
    have hiff : (_get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 1#5) ↔ map = 1 := by
      rw [g0]; rcases hmap with rfl | rfl <;> simp
    refine ⟨pfOf 0xC4#8 0#4, _, _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec3_holds _ _,
      ⟨g1, g2, g3, g4, g5, g6, g7⟩, ?_⟩
    intro s hc modrm sb hm hs
    rw [hfde]
    rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · rw [vex3_decode_run h hrip 2 (fun k hk => hc k (by omega))
        (pfOf_lck 0xC4#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _) hm3
        (b2 := (vex3b2 w vvvv l pp).toBitVec)
        (by simpa using hb 2 (by simp)) (by simpa using hb 3 (by simp)) hm (hmp _) hns
        (pc.setWidth 48)]
      simp only [hiff]
    · rw [vex3_decode_sib_run h hrip 2 (fun k hk => hc k (by omega))
        (pfOf_lck 0xC4#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _) hm3
        (b2 := (vex3b2 w vvvv l pp).toBitVec)
        (by simpa using hb 2 (by simp)) (by simpa using hb 3 (by simp)) hm hsb (hmp _) hys
        (pc.setWidth 48)]
      simp only [hiff]

end KrakenRefinement.Sim.Vex
