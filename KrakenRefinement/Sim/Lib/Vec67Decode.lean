import KrakenRefinement.Sim.Forms.Vex.DecodeMem
import KrakenRefinement.Model.Lib.Vec67Vex

/-!
# Stage T2 (item 3): fetch and decode of a VEX memory form after `67`, model side

`decode_vex_m67`: `decode_vex_m` (`Sim/Forms/Vex/DecodeMem.lean`) for the bytes
`67 ++ Enc.vexPrefix … ++ [opc] ++ ModRM (++ SIB) ++ …`: the prefix scan records `adr = 67`
(`pre67_run`, the prefix vector `pfA`), the VEX prefix is read as without it (`fde_vex_run`), and
the map's decode (`vex2_decode_run67` …) reaches the executor with the same decoded fields as at
address size 64, one byte later.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Addr32 KrakenRefinement.Model.Vec67

namespace KrakenRefinement.Sim.Vex

variable [SailChoice]

theorem decode_vex_m67 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {vex3 r x b : Bool} {map : Nat}
    (hmap : map = 1 ∨ map = 2) {w : Bool} {vvvv : Nat} {l : Bool} {pp : Nat} (hv : vvvv < 16)
    (hp : pp < 4) {opc : UInt8} {bs : List UInt8}
    (hbs : ∃ t, bs = [0x67] ++ Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc] ++ t)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc0 : ∀ j ≤ ([0x67] ++ Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length,
      Canonical (pc + BitVec.ofNat 64 j))
    (hop : opc.toBitVec ≠ 0x77#8) :
    ∃ pf vp d, _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_lck pf = 0 ∧ d.Holds vp ∧ DecOf d r x b w vvvv l pp ∧
      ∀ (s : Nat), (∀ j ≤ ([0x67] ++ Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length +
        1 + s, Canonical (pc + BitVec.ofNat 64 j)) → ∀ {modrm sb : BitVec 8},
      σ.mem[memKey (pc + BitVec.ofNat 64
        ([0x67] ++ Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length)]? = some modrm →
      ((s = 0 ∧ x86_decode_sib_p modrm false = false ∧ sb = 0#8) ∨
        (s = 1 ∧ x86_decode_sib_p modrm false = true ∧
          σ.mem[memKey (pc + BitVec.ofNat 64
            (([0x67] ++ Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length + 1))]? =
              some sb)) →
      (x86_fetch_decode_execute ()).run σ =
        ((if map = 1 then vex_0f_execute else vex_0f38_execute) .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64
            (([0x67] ++ Enc.vexPrefix vex3 r x b map w vvvv l pp ++ [opc]).length + 1 +
              s)).setWidth 48)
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
    have hpre := pre67_run h hrip (op := 0xC5#8) (fun k hk => hc0 k (by omega))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) (by decide) (by decide)
    have hfde := fde_vex_run h hrip 1 (by omega) (fun k hk => hc0 k (by omega)) hpre
      (pfA_num _ _) (pfA_nxt _ _) (by decide) (b1 := (vex2b r vvvv l pp).toBitVec)
      (by simpa using hb 2 (by simp))
    refine ⟨pfA 0xC5#8 1#4, _, _, pfA_adr _ _, pfA_seg _ _, pfA_lck _ _, dec2_holds _,
      ⟨f1, f2, f3, f4, f5, f6, f7⟩, ?_⟩
    intro s hc modrm sb hm hs
    rw [hfde]
    rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · exact vex2_decode_run67 h hrip 3 (fun k hk => hc k (by omega))
        (pfA_lck 0xC5#8 1#4) (pfA_rep _ _) (pfA_opr _ _) (pfA_adr _ _)
        (b1 := (vex2b r vvvv l pp).toBitVec)
        (by simpa using hb 3 (by simp)) hm (hmp _) hns (pc.setWidth 48)
    · exact vex2_decode_sib_run67 h hrip 3 (fun k hk => hc k (by omega))
        (pfA_lck 0xC5#8 1#4) (pfA_rep _ _) (pfA_opr _ _) (pfA_adr _ _)
        (b1 := (vex2b r vvvv l pp).toBitVec)
        (by simpa using hb 3 (by simp)) hm hsb (hmp _) hys (pc.setWidth 48)
  · subst hP
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hb hc0 ⊢
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := vex3b_fields r x b w l map vvvv pp hmap hv hp
    have hpre := pre67_run h hrip (op := 0xC4#8) (fun k hk => hc0 k (by omega))
      (by simpa using hb 0 (by simp)) (by simpa using hb 1 (by simp)) (by decide) (by decide)
    have hfde := fde_vex_run h hrip 1 (by omega) (fun k hk => hc0 k (by omega)) hpre
      (pfA_num _ _) (pfA_nxt _ _) (by decide) (b1 := (vex3b1 r x b map).toBitVec)
      (by simpa using hb 2 (by simp))
    have hm3 : _get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 1#5 ∨
        _get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 2#5 := by
      rw [g0]; rcases hmap with rfl | rfl <;> simp
    have hiff : (_get_vex3_byte1_m_mmmm (vex3b1 r x b map).toBitVec = 1#5) ↔ map = 1 := by
      rw [g0]; rcases hmap with rfl | rfl <;> simp
    refine ⟨pfA 0xC4#8 1#4, _, _, pfA_adr _ _, pfA_seg _ _, pfA_lck _ _, dec3_holds _ _,
      ⟨g1, g2, g3, g4, g5, g6, g7⟩, ?_⟩
    intro s hc modrm sb hm hs
    rw [hfde]
    rcases hs with ⟨rfl, hns, rfl⟩ | ⟨rfl, hys, hsb⟩
    · rw [vex3_decode_run67 h hrip 3 (fun k hk => hc k (by omega))
        (pfA_lck 0xC4#8 1#4) (pfA_rep _ _) (pfA_opr _ _) (pfA_adr _ _) hm3
        (b2 := (vex3b2 w vvvv l pp).toBitVec)
        (by simpa using hb 3 (by simp)) (by simpa using hb 4 (by simp)) hm (hmp _) hns
        (pc.setWidth 48)]
      simp only [hiff]
    · rw [vex3_decode_sib_run67 h hrip 3 (fun k hk => hc k (by omega))
        (pfA_lck 0xC4#8 1#4) (pfA_rep _ _) (pfA_opr _ _) (pfA_adr _ _) hm3
        (b2 := (vex3b2 w vvvv l pp).toBitVec)
        (by simpa using hb 3 (by simp)) (by simpa using hb 4 (by simp)) hm hsb (hmp _) hys
        (pc.setWidth 48)]
      simp only [hiff]

end KrakenRefinement.Sim.Vex
