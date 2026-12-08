import KrakenRefinement.Sim.Forms.Vex.Fields
import KrakenRefinement.Sim.Forms.Sse.Decode

/-!
# Fetch and decode of the encoder's VEX instructions, model side

`decode_vex`: for the bytes `Enc.vexPrefix … ++ [opc, ModRM]` with mod = 11 (no legacy prefix,
no SIB), the model's fetch and decode reaches the map's executor (`vex_0f_execute` for map 1,
`vex_0f38_execute` for map 2) with a prefix vector `vp` whose decoded fields `d` are the
encoder's parameters. `decode_vex_plain`: the same for an opcode without ModRM (`vzeroupper`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex

namespace KrakenRefinement.Sim.Vex

/-- The decoded fields of the encoder's prefix `vexPrefix _ r x b _ w vvvv l pp`. -/
structure DecOf (d : VexDec) (r x b w : Bool) (vvvv : Nat) (l : Bool) (pp : Nat) : Prop where
  r : d.r = vbit (!r)
  x : d.x = vbit (!x)
  b : d.b = vbit (!b)
  w : d.w = vbit w
  vvvv : d.vvvv = BitVec.ofNat 4 (15 - vvvv)
  l : d.l = vbit l
  pp : d.pp = BitVec.ofNat 2 pp

variable [SailChoice]

theorem decode_vex {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {vex3 r x b : Bool} {map : Nat} (hmap : map = 1 ∨ map = 2)
    {w : Bool} {vvvv : Nat} {l : Bool} {pp : Nat} (hv : vvvv < 16) (hp : pp < 4)
    {opc mb : UInt8} {bs : List UInt8}
    (hbs : bs = Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc, mb])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j))
    (hmod : _get_modr_m_mod mb.toBitVec = 3#2) (hop : opc.toBitVec ≠ 0x77#8) :
    ∃ pf vp d, _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ _get_prefixes_lck pf = 0 ∧
      d.Holds vp ∧ DecOf d r x b w vvvv l pp ∧
      (x86_fetch_decode_execute ()).run σ =
        ((if map = 1 then vex_0f_execute else vex_0f38_execute) .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf 0#8 vp opc.toBitVec mb.toBitVec
          0#8).run σ := by
  have hns : x86_decode_sib_p mb.toBitVec false = false := by
    simp [x86_decode_sib_p, hmod]
  have hmp : ∀ vp, vex_opcode_modr_m_p vp opc.toBitVec = true := fun vp => by
    simp [vex_opcode_modr_m_p, hop]
  rw [vexPrefix_eq] at hbs
  split at hbs
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
    subst hbs
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := vex2b_fields r l vvvv pp hv hp
    have hpre := pre_none_run h hrip (op := 0xC5#8) (by simpa using hb 0 (by simp)) (by decide)
      (by decide)
    have hfde := fde_vex_run h hrip 0 (by omega) (fun k hk => hc k (by simp; omega)) hpre
      (pfOf_num _ _) (pfOf_nxt _ _) (by decide) (b1 := (vex2b r vvvv l pp).toBitVec)
      (by simpa using hb 1 (by simp))
    have hdec := vex2_decode_run h hrip 2 (fun k hk => hc k (by simp; omega))
      (pfOf_lck 0xC5#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _)
      (b1 := (vex2b r vvvv l pp).toBitVec)
      (by simpa using hb 2 (by simp)) (by simpa using hb 3 (by simp)) (hmp _) hns
      (pc.setWidth 48)
    refine ⟨pfOf 0xC5#8 0#4, _, _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec2_holds _,
      ⟨f1, f2, f3, f4, f5, f6, f7⟩, ?_⟩
    rw [hfde]
    exact hdec
  · subst hbs
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := vex3b_fields r x b w l map vvvv pp hmap hv hp
    have hpre := pre_none_run h hrip (op := 0xC4#8) (by simpa using hb 0 (by simp)) (by decide)
      (by decide)
    have hfde := fde_vex_run h hrip 0 (by omega) (fun k hk => hc k (by simp; omega)) hpre
      (pfOf_num _ _) (pfOf_nxt _ _) (by decide) (b1 := (vex3b1 r x b map).toBitVec)
      (by simpa using hb 1 (by simp))
    have hm : _get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 1#5 ∨
        _get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 2#5 := by
      rw [g0]; rcases hmap with rfl | rfl <;> simp
    have hdec := vex3_decode_run h hrip 2 (fun k hk => hc k (by simp; omega))
      (pfOf_lck 0xC4#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _) hm
      (b2 := (vex3b2 w vvvv l pp).toBitVec)
      (by simpa using hb 2 (by simp)) (by simpa using hb 3 (by simp))
      (by simpa using hb 4 (by simp)) (hmp _) hns (pc.setWidth 48)
    refine ⟨pfOf 0xC4#8 0#4, _, _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec3_holds _ _,
      ⟨g1, g2, g3, g4, g5, g6, g7⟩, ?_⟩
    rw [hfde, hdec]
    have : (_get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 1#5) ↔ map = 1 := by
      rw [g0]; rcases hmap with rfl | rfl <;> simp
    simp only [this]
    rfl

/-- `decode_vex` for `77` in map 1 (`vzeroupper`, no ModRM), with VEX.R/X/B/W clear. -/
theorem decode_vex_plain {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {vex3 : Bool} {vvvv : Nat} {l : Bool} {pp : Nat}
    (hv : vvvv < 16) (hp : pp < 4) {bs : List UInt8}
    (hbs : bs = Enc.vexPrefix vex3 false false false 1 false vvvv l pp ++ [0x77])
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ pf vp d, _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ _get_prefixes_lck pf = 0 ∧
      d.Holds vp ∧ DecOf d false false false false vvvv l pp ∧
      (x86_fetch_decode_execute ()).run σ =
        (vex_0f_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf 0#8 vp 0x77#8 0#8 0#8).run σ := by
  rw [vexPrefix_eq] at hbs
  split at hbs
  · subst hbs
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := vex2b_fields false l vvvv pp hv hp
    have hpre := pre_none_run h hrip (op := 0xC5#8) (by simpa using hb 0 (by simp)) (by decide)
      (by decide)
    have hfde := fde_vex_run h hrip 0 (by omega) (fun k hk => hc k (by simp; omega)) hpre
      (pfOf_num _ _) (pfOf_nxt _ _) (by decide) (b1 := (vex2b false vvvv l pp).toBitVec)
      (by simpa using hb 1 (by simp))
    have hdec := vex2_decode_plain_run h hrip 2 (fun k hk => hc k (by simp; omega))
      (pfOf_lck 0xC5#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _)
      (b1 := (vex2b false vvvv l pp).toBitVec) (by simpa using hb 2 (by simp))
      (by simp [vex_opcode_modr_m_p, vex_prefixes_map_p, vp2_byte0]; decide) (pc.setWidth 48)
    refine ⟨pfOf 0xC5#8 0#4, _, _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec2_holds _,
      ⟨f1, f2, f3, f4, f5, f6, f7⟩, ?_⟩
    rw [hfde]
    exact hdec
  · subst hbs
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ :=
      vex3b_fields false false false false l 1 vvvv pp (.inl rfl) hv hp
    have hpre := pre_none_run h hrip (op := 0xC4#8) (by simpa using hb 0 (by simp)) (by decide)
      (by decide)
    have hfde := fde_vex_run h hrip 0 (by omega) (fun k hk => hc k (by simp; omega)) hpre
      (pfOf_num _ _) (pfOf_nxt _ _) (by decide) (b1 := (vex3b1 false false false 1).toBitVec)
      (by simpa using hb 1 (by simp))
    have hdec := vex3_decode_plain_run h hrip 2 (fun k hk => hc k (by simp; omega))
      (pfOf_lck 0xC4#8 0#4) (pfOf_rep _ _) (pfOf_opr _ _) (pfOf_adr _ _) (by rw [g0])
      (b2 := (vex3b2 false vvvv l pp).toBitVec)
      (by simpa using hb 2 (by simp)) (by simpa using hb 3 (by simp))
      (by simp [vex_opcode_modr_m_p, vex_prefixes_map_p, vp3_byte0, vp3_byte1, Mk_vex3_byte1, g0]
          decide)
      (pc.setWidth 48)
    refine ⟨pfOf 0xC4#8 0#4, _, _, pfOf_adr _ _, pfOf_seg _ _, pfOf_lck _ _, dec3_holds _ _,
      ⟨g1, g2, g3, g4, g5, g6, g7⟩, ?_⟩
    rw [hfde]
    exact hdec

end KrakenRefinement.Sim.Vex
