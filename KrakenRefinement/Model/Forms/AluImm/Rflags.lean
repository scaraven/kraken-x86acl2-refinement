import KrakenRefinement.Model.Lib.AluSpec

/-!
# Stage C2 (B2 `AluImm`): `write_user_rflags` with any undefined mask

`write_user_rflags u m` writes CF PF AF ZF SF OF in turn: the bit of `u` where `m` is clear, a
bit from the choice source where `m` is set. `write_user_rflags_ex` states the result for every
mask: rflags becomes `updFlags f c p a z s o` for some six bits, each equal to `u`'s bit where `m`
is clear, and the choice state moves to some new value. The shifts and rotates use masks with
AF, OF or both set (Kraken quantifies over every value of those flags, so the model's draw is
one of Kraken's successors).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.AluImm

variable [SailChoice]

/-- One flag of `write_user_rflags`: an undefined draw when the mask bit is set, `u`'s bit
otherwise. -/
theorem wur_block (get : BitVec 32 → BitVec 1) (upd : BitVec 32 → BitVec 1 → BitVec 32)
    (m u : BitVec 32) {σ : XState} {g : BitVec 32} (hg : σ.regs.get? .rflags = some g) :
    ∃ b cs, (get m ≠ 1#1 → b = get u) ∧
      ((if ((get m == 1#1) : Bool) then
          (do
            let rflags_var ← (( do readReg Register.rflags ) : SailM (BitVec 32) )
            let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
            writeReg Register.rflags (upd rflags_var sailval))
        else
          (do
            let rflags_var ← (( do readReg Register.rflags ) : SailM (BitVec 32) )
            writeReg Register.rflags (upd rflags_var (get u))) : SailM Unit).run σ =
        .ok () { σ with regs := σ.regs.insert .rflags (upd g b), choiceState := cs }) := by
  by_cases hm : get m = 1#1
  · refine ⟨undefBit σ, undefNext σ, fun h => absurd hm h, ?_⟩
    simp only [hm, beq_self_eq_true, ↓reduceIte, run_bind, readReg_run hg, undef_flg,
      undef_flg_logic, undef_read, undef_read_logic, undefined_nat_run, run_pure, writeReg_run]
    rfl
  · refine ⟨get u, σ.choiceState, fun _ => rfl, ?_⟩
    have : (get m == 1#1) = false := by simpa using hm
    simp only [this, Bool.false_eq_true, ↓reduceIte, run_bind, readReg_run hg, writeReg_run]

/-- `wur_block` followed by the rest of `write_user_rflags` (the `do` notation copies the rest into
both branches of the `if`). -/
theorem wur_blockK (get : BitVec 32 → BitVec 1) (upd : BitVec 32 → BitVec 1 → BitVec 32)
    (m u : BitVec 32) {σ : XState} {g : BitVec 32} (hg : σ.regs.get? .rflags = some g) :
    ∃ b cs, (get m ≠ 1#1 → b = get u) ∧ ∀ K : SailM Unit,
      ((if ((get m == 1#1) : Bool) then
          (do
            (do
              let rflags_var ← (( do readReg Register.rflags ) : SailM (BitVec 32) )
              let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
              writeReg Register.rflags (upd rflags_var sailval))
            K)
        else
          (do
            (do
              let rflags_var ← (( do readReg Register.rflags ) : SailM (BitVec 32) )
              writeReg Register.rflags (upd rflags_var (get u)))
            K) : SailM Unit).run σ =
        K.run { σ with regs := σ.regs.insert .rflags (upd g b), choiceState := cs }) := by
  obtain ⟨b, cs, hb, h⟩ := wur_block get upd m u hg
  refine ⟨b, cs, hb, fun K => ?_⟩
  split <;> rename_i hc <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h <;>
    rw [run_bind, h]

theorem write_user_rflags_ex (u m : BitVec 32) {σ : XState} {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c p a z s o cs,
      (_get_rflagsbits_cf m ≠ 1#1 → c = _get_rflagsbits_cf u) ∧
      (_get_rflagsbits_pf m ≠ 1#1 → p = _get_rflagsbits_pf u) ∧
      (_get_rflagsbits_af m ≠ 1#1 → a = _get_rflagsbits_af u) ∧
      (_get_rflagsbits_zf m ≠ 1#1 → z = _get_rflagsbits_zf u) ∧
      (_get_rflagsbits_sf m ≠ 1#1 → s = _get_rflagsbits_sf u) ∧
      (_get_rflagsbits_of m ≠ 1#1 → o = _get_rflagsbits_of u) ∧
      (write_user_rflags u m).run σ =
        .ok ()
          { σ with regs := σ.regs.insert .rflags (updFlags f c p a z s o), choiceState := cs } := by
  obtain ⟨c, cs1, hc, h1⟩ := wur_blockK _get_rflagsbits_cf _update_rflagsbits_cf m u hf
  let g1 := _update_rflagsbits_cf f c
  obtain ⟨p, cs2, hp, h2⟩ := wur_blockK _get_rflagsbits_pf _update_rflagsbits_pf m u
    (σ := { σ with regs := σ.regs.insert .rflags g1, choiceState := cs1 })
    (Std.ExtDHashMap.get?_insert_self ..)
  let g2 := _update_rflagsbits_pf g1 p
  obtain ⟨a, cs3, ha, h3⟩ := wur_blockK _get_rflagsbits_af _update_rflagsbits_af m u
    (σ := { σ with regs := σ.regs.insert .rflags g2, choiceState := cs2 })
    (Std.ExtDHashMap.get?_insert_self ..)
  let g3 := _update_rflagsbits_af g2 a
  obtain ⟨z, cs4, hz, h4⟩ := wur_blockK _get_rflagsbits_zf _update_rflagsbits_zf m u
    (σ := { σ with regs := σ.regs.insert .rflags g3, choiceState := cs3 })
    (Std.ExtDHashMap.get?_insert_self ..)
  let g4 := _update_rflagsbits_zf g3 z
  obtain ⟨sf, cs5, hs, h5⟩ := wur_blockK _get_rflagsbits_sf _update_rflagsbits_sf m u
    (σ := { σ with regs := σ.regs.insert .rflags g4, choiceState := cs4 })
    (Std.ExtDHashMap.get?_insert_self ..)
  let g5 := _update_rflagsbits_sf g4 sf
  obtain ⟨o, cs6, ho, h6⟩ := wur_block _get_rflagsbits_of _update_rflagsbits_of m u
    (σ := { σ with regs := σ.regs.insert .rflags g5, choiceState := cs5 })
    (Std.ExtDHashMap.get?_insert_self ..)
  refine ⟨c, p, a, z, sf, o, cs6, hc, hp, ha, hz, hs, ho, ?_⟩
  rw [write_user_rflags, run_bind, readReg_run hf]
  dsimp only
  rw [h1]
  rw [h2]
  dsimp only
  simp only [insert_insert_same]
  rw [h3]
  dsimp only
  simp only [insert_insert_same]
  rw [h4]
  dsimp only
  simp only [insert_insert_same]
  rw [h5]
  dsimp only
  simp only [insert_insert_same]
  rw [h6]
  simp only [insert_insert_same]
  rfl

end KrakenRefinement.Model.AluImm
