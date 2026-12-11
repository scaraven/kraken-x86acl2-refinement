import KrakenRefinement.Ext.UpstreamOps.Guard

/-!
# Group A has no upstream-only operation, one batch at a time

One lemma `<b>_not_upstreamOp : ∀ i, S_<b> i → upstreamOpB i = false` per batch of `S_A`
(`Ext/Set.lean`), each by `upstream_guard` (`xchg_not_upstreamOp` by cases, see its docstring),
and `A_not_upstreamOp` from them by `upstream_cases`. A batch appended to `S_A` appends its lemma
and its name to the list (recipe in `Ext/UpstreamOps.lean`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim

theorem unary2_not_upstreamOp : ∀ i, Sim.Unary2.S_unary2 i → upstreamOpB i = false := by upstream_guard

theorem shift2_not_upstreamOp : ∀ i, Sim.Shift2.S_shift2 i → upstreamOpB i = false := by upstream_guard

theorem extMisc_not_upstreamOp : ∀ i, Sim.ExtMisc.S_extMisc i → upstreamOpB i = false := by upstream_guard

theorem aluCarry_not_upstreamOp : ∀ i, AluCarry.S_aluCarry i → upstreamOpB i = false := by upstream_guard

theorem reg32_not_upstreamOp : ∀ i, Reg32.S_reg32 i → upstreamOpB i = false := by upstream_guard

theorem narrow_not_upstreamOp : ∀ i, Sim.Narrow.S_narrow i → upstreamOpB i = false := by upstream_guard

theorem narrowRI_not_upstreamOp : ∀ i, Sim.Narrow.S_narrowRI i → upstreamOpB i = false := by upstream_guard

theorem bt_not_upstreamOp : ∀ i, Sim.Bt.S_bt i → upstreamOpB i = false := by upstream_guard

theorem memSrc_not_upstreamOp : ∀ i, Sim.MemSrc.S_memSrc i → upstreamOpB i = false := by upstream_guard

theorem memIx_not_upstreamOp : ∀ i, Sim.MemIx.S_memIx i → upstreamOpB i = false := by upstream_guard

theorem bts_not_upstreamOp : ∀ i, Sim.Bts.S_bts i → upstreamOpB i = false := by upstream_guard

theorem bts16_not_upstreamOp : ∀ i, Sim.Bts.S_bts16 i → upstreamOpB i = false := by upstream_guard

theorem narrowShift_not_upstreamOp : ∀ i, Sim.NarrowShift.S_narrowShift i → upstreamOpB i = false := by upstream_guard

theorem narrowCarry_not_upstreamOp : ∀ i, Sim.NarrowCarry.S_narrowCarry i → upstreamOpB i = false := by upstream_guard

theorem narrowMul_not_upstreamOp : ∀ i, Sim.NarrowMul.S_narrowMul i → upstreamOpB i = false := by upstream_guard

theorem narrowImul_not_upstreamOp : ∀ i, Sim.NarrowImul.S_narrowImul i → upstreamOpB i = false := by upstream_guard

theorem bitCount_not_upstreamOp : ∀ i, Sim.BitCount.S_bitCount i → upstreamOpB i = false := by upstream_guard

theorem rmwAlu_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwAlu i → upstreamOpB i = false := by upstream_guard

theorem rmwCarry_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwCarry i → upstreamOpB i = false := by upstream_guard

theorem rmwUnary_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwUnary i → upstreamOpB i = false := by upstream_guard

theorem rmwShift_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwShift i → upstreamOpB i = false := by upstream_guard

theorem rmwShiftN_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwShiftN i → upstreamOpB i = false := by upstream_guard

theorem rmwShxd_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwShxd i → upstreamOpB i = false := by upstream_guard

theorem addrAny_not_upstreamOp : ∀ i, Sim.AddrAny.S_addrAny i → upstreamOpB i = false := by upstream_guard

/-- By hand rather than `upstream_guard`: its splitting does not reach the `Option.map` base of
`XchgMR32Any`. -/
theorem xchg_not_upstreamOp : ∀ i, Sim.Xchg.S_xchg i → upstreamOpB i = false := by
  rintro _ ⟨w, ⟨aw, d, s, rfl⟩ | ⟨b, ix, e, r, rfl⟩ | ⟨mA, r, rfl⟩ | ⟨bo, ix, e, r, rfl⟩⟩
  · cases aw <;> cases w <;> rfl
  · cases w <;> rfl
  · cases w <;> rfl
  · cases bo <;> cases w <;> rfl

theorem rmwAny_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwAny i → upstreamOpB i = false := by
  upstream_guard

theorem rmwAny32_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwAny32 i → upstreamOpB i = false := by
  upstream_guard

/-- By hand, not `upstream_guard`: `upstreamOpB` flags a bit count at address size 32 with a `rip`
base, so each case splits the operand's base and closes the `rip` case by the batch's no-rip
conjunct. -/
theorem bitCountAny32_not_upstreamOp :
    ∀ i, Sim.BitCount32.S_bitCountAny32 i → upstreamOpB i = false := by
  intro i h
  unfold Sim.BitCount32.S_bitCountAny32 at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    obtain ⟨d, ⟨bo, ix, e⟩, hb, rfl⟩ := h
    rcases bo with _ | (r | _)
    · rfl
    · rfl
    · exact absurd rfl hb

theorem p2BtcMR_not_upstreamOp : ∀ i, Sim.P2.S_p2BtcMR i → upstreamOpB i = false := by
  upstream_guard

/-- No instruction of `S_A` has an operation upstream Kraken added, except the forms stages S1, S3,
T1, T4, T5 and P2 proved. -/
theorem t3_not_upstreamOp : ∀ i, Sim.T3.S_t3 i → upstreamOpB i = false := by upstream_guard
theorem t4Mul_not_upstreamOp : ∀ i, Sim.T4.S_t4Mul i → upstreamOpB i = false := by upstream_guard

theorem t4Shxd16_not_upstreamOp : ∀ i, Sim.T4.S_t4Shxd16 i → upstreamOpB i = false := by upstream_guard

theorem t4Shxd16M_not_upstreamOp : ∀ i, Sim.T4.S_t4Shxd16M i → upstreamOpB i = false := by
  upstream_guard

theorem t4BtcM_not_upstreamOp : ∀ i, Sim.T4.S_t4BtcM i → upstreamOpB i = false := by
  upstream_guard

theorem p1_not_upstreamOp : ∀ i, Sim.PushPop.S_p1 i → upstreamOpB i = false := by upstream_guard

theorem p1a32_not_upstreamOp : ∀ i, Sim.PushPop.S_p1a32 i → upstreamOpB i = false := by
  upstream_guard

theorem adx_not_upstreamOp : ∀ i, Sim.Adx.S_adx i → upstreamOpB i = false := by upstream_guard

theorem rmwShiftNAll_not_upstreamOp : ∀ i, Sim.Rmw.S_rmwShiftNAll i → upstreamOpB i = false := by
  upstream_guard

/-- No instruction of `S_A` has an operation upstream Kraken added, except the forms stages S1 and
S3 and round 3 stage T4 (`btc [m], imm8`) proved. -/
theorem A_not_upstreamOp : ∀ i, S_A i → upstreamOpB i = false := by
  intro i h
  unfold S_A at h
  upstream_cases [
    unary2_not_upstreamOp,
    shift2_not_upstreamOp,
    extMisc_not_upstreamOp,
    aluCarry_not_upstreamOp,
    reg32_not_upstreamOp,
    narrow_not_upstreamOp,
    narrowRI_not_upstreamOp,
    bt_not_upstreamOp,
    memSrc_not_upstreamOp,
    memIx_not_upstreamOp,
    bts_not_upstreamOp,
    bts16_not_upstreamOp,
    narrowShift_not_upstreamOp,
    narrowCarry_not_upstreamOp,
    narrowMul_not_upstreamOp,
    narrowImul_not_upstreamOp,
    bitCount_not_upstreamOp,
    rmwAlu_not_upstreamOp,
    rmwCarry_not_upstreamOp,
    rmwUnary_not_upstreamOp,
    rmwShift_not_upstreamOp,
    rmwShiftN_not_upstreamOp,
    rmwShxd_not_upstreamOp,
    addrAny_not_upstreamOp,
    xchg_not_upstreamOp,
    t3_not_upstreamOp,
    t4Mul_not_upstreamOp,
    t4Shxd16_not_upstreamOp,
    t4Shxd16M_not_upstreamOp,
    t4BtcM_not_upstreamOp,
    rmwAny_not_upstreamOp,
    rmwAny32_not_upstreamOp,
    bitCountAny32_not_upstreamOp,
    p1_not_upstreamOp,
    p1a32_not_upstreamOp,
    p2BtcMR_not_upstreamOp,
    adx_not_upstreamOp]
    rmwShiftNAll_not_upstreamOp]

end KrakenRefinement.Ext
