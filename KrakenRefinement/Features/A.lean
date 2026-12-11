import KrakenRefinement.Features.Guard

/-!
# Feature bounds of the `S_A` batches

One lemma per batch of `S_A` (`Ext/Set.lean`): `feat_<b> : ∀ i, S_<b> i → featuresNeeded i ⊆ F`,
by `feat_guard`. A batch appended to `S_A` appends its lemma here and its name to the list of
`features_A` (`Features/Sets.lean`).
-/

namespace KrakenRefinement.Features

open KrakenRefinement KrakenRefinement.Sim

theorem feat_unary2 : ∀ i, Sim.Unary2.S_unary2 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_shift2 : ∀ i, Sim.Shift2.S_shift2 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_extMisc : ∀ i, Sim.ExtMisc.S_extMisc i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_aluCarry : ∀ i, AluCarry.S_aluCarry i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_reg32 : ∀ i, Reg32.S_reg32 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_narrow : ∀ i, Sim.Narrow.S_narrow i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_narrowRI : ∀ i, Sim.Narrow.S_narrowRI i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_bt : ∀ i, Sim.Bt.S_bt i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_memSrc : ∀ i, Sim.MemSrc.S_memSrc i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_memIx : ∀ i, Sim.MemIx.S_memIx i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_bts : ∀ i, Sim.Bts.S_bts i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_bts16 : ∀ i, Sim.Bts.S_bts16 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_narrowShift : ∀ i, Sim.NarrowShift.S_narrowShift i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_narrowCarry : ∀ i, Sim.NarrowCarry.S_narrowCarry i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_narrowMul : ∀ i, Sim.NarrowMul.S_narrowMul i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_narrowImul : ∀ i, Sim.NarrowImul.S_narrowImul i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_bitCount :
    ∀ i, Sim.BitCount.S_bitCount i → featuresNeeded i ⊆ [.bmi1, .lzcnt, .popcnt] := by
  feat_guard

theorem feat_rmwAlu : ∀ i, Sim.Rmw.S_rmwAlu i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_rmwCarry : ∀ i, Sim.Rmw.S_rmwCarry i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_rmwUnary : ∀ i, Sim.Rmw.S_rmwUnary i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_rmwShift : ∀ i, Sim.Rmw.S_rmwShift i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_rmwShiftN : ∀ i, Sim.Rmw.S_rmwShiftN i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_rmwShxd : ∀ i, Sim.Rmw.S_rmwShxd i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_addrAny :
    ∀ i, Sim.AddrAny.S_addrAny i → featuresNeeded i ⊆ [.bmi1, .lzcnt, .popcnt] := by
  feat_guard

theorem feat_xchg : ∀ i, Sim.Xchg.S_xchg i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_t3 : ∀ i, Sim.T3.S_t3 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_t4Mul : ∀ i, Sim.T4.S_t4Mul i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_t4Shxd16 : ∀ i, Sim.T4.S_t4Shxd16 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_t4Shxd16M : ∀ i, Sim.T4.S_t4Shxd16M i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_t4BtcM : ∀ i, Sim.T4.S_t4BtcM i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_rmwAny : ∀ i, Sim.Rmw.S_rmwAny i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_rmwAny32 : ∀ i, Sim.Rmw.S_rmwAny32 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_bitCountAny32 :
    ∀ i, Sim.BitCount32.S_bitCountAny32 i → featuresNeeded i ⊆ [.bmi1, .lzcnt, .popcnt] := by
  feat_guard

theorem feat_p1 : ∀ i, Sim.PushPop.S_p1 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_p1a32 : ∀ i, Sim.PushPop.S_p1a32 i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_p2BtcMR : ∀ i, Sim.P2.S_p2BtcMR i → featuresNeeded i ⊆ [] := by
  feat_guard

theorem feat_adx : ∀ i, Sim.Adx.S_adx i → featuresNeeded i ⊆ [.adx] := by
  feat_guard

theorem feat_rmwShiftNAll : ∀ i, Sim.Rmw.S_rmwShiftNAll i → featuresNeeded i ⊆ [] := by
  feat_guard

end KrakenRefinement.Features
