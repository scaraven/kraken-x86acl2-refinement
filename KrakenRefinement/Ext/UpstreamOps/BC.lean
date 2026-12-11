import KrakenRefinement.Ext.UpstreamOps.Guard

/-!
# `S_xmss3a20`, group B, `S_sse` and group C have no upstream-only operation

One lemma `<b>_not_upstreamOp : ∀ i, P i → upstreamOpB i = false` per disjunct `P` of
`S_xmss3a20`, `S_B`, `Sim.Sse.S_sse` and `S_C`, each by `upstream_guard`, and the four
combinations by `upstream_cases`. A batch appended to `S_B` or `S_C` appends its lemma and its
name to that list (recipe in `Ext/UpstreamOps.lean`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Programs3a20

/-! ## `S_xmss3a20` -/

theorem xmss_not_upstreamOp : ∀ i, Sim.S_xmss i → upstreamOpB i = false := by upstream_guard

theorem movMI32_not_upstreamOp : ∀ i, Programs3a20.MovMI32.MovMI32 i → upstreamOpB i = false := by upstream_guard

theorem xmss3a20_not_upstreamOp : ∀ i, S_xmss3a20 i → upstreamOpB i = false := by
  intro i h
  unfold S_xmss3a20 at h
  upstream_cases [
    xmss_not_upstreamOp,
    movMI32_not_upstreamOp]

/-! ## Group B -/

theorem rot816_not_upstreamOp : ∀ i, Sim.Rot816.S_rot816 i → upstreamOpB i = false := by upstream_guard

theorem addr32_not_upstreamOp : ∀ i, Sim.Addr32.S_addr32 i → upstreamOpB i = false := by upstream_guard

theorem string_not_upstreamOp : ∀ i, Sim.Rep.S_string i → upstreamOpB i = false := by upstream_guard

theorem rot816X_not_upstreamOp : ∀ i, Sim.Rot816X.S_rot816X i → upstreamOpB i = false := by
  upstream_guard

theorem B_not_upstreamOp : ∀ i, S_B i → upstreamOpB i = false := by
  intro i h
  unfold S_B at h
  upstream_cases [
    rot816_not_upstreamOp,
    addr32_not_upstreamOp,
    string_not_upstreamOp,
    rot816X_not_upstreamOp]

/-! ## `S_sse` -/

theorem sseMovRR_not_upstreamOp : ∀ i, Sim.Sse.SseMovRR i → upstreamOpB i = false := by upstream_guard

theorem sseMovLoad_not_upstreamOp : ∀ i, Sim.Sse.SseMovLoad i → upstreamOpB i = false := by upstream_guard

theorem sseMovStore_not_upstreamOp : ∀ i, Sim.Sse.SseMovStore i → upstreamOpB i = false := by upstream_guard

theorem sseArithRR_not_upstreamOp : ∀ i, Sim.Sse.SseArithRR i → upstreamOpB i = false := by upstream_guard

theorem sseArithM_not_upstreamOp : ∀ i, Sim.Sse.SseArithM i → upstreamOpB i = false := by upstream_guard

theorem sse_not_upstreamOp : ∀ i, Sim.Sse.S_sse i → upstreamOpB i = false := by
  intro i h
  unfold Sim.Sse.S_sse at h
  upstream_cases [
    sseMovRR_not_upstreamOp,
    sseMovLoad_not_upstreamOp,
    sseMovStore_not_upstreamOp,
    sseArithRR_not_upstreamOp,
    sseArithM_not_upstreamOp]

/-! ## Group C -/

theorem vex_not_upstreamOp : ∀ i, Sim.Vex.S_vex i → upstreamOpB i = false := by upstream_guard

theorem vexPadd_not_upstreamOp : ∀ i, Sim.Vex.S_vexPadd i → upstreamOpB i = false := by upstream_guard

theorem mulx_not_upstreamOp : ∀ i, Sim.Vex.S_mulx i → upstreamOpB i = false := by upstream_guard

theorem vexMem_not_upstreamOp : ∀ i, Sim.Vex.S_vexMem i → upstreamOpB i = false := by upstream_guard

theorem mulxMem_not_upstreamOp : ∀ i, Sim.MemSrc.S_mulxMem i → upstreamOpB i = false := by upstream_guard

theorem vpadddMem_not_upstreamOp : ∀ i, Sim.MemSrc.S_vpadddMem i → upstreamOpB i = false := by upstream_guard

theorem bmi2_not_upstreamOp : ∀ i, Sim.Vex.S_bmi2 i → upstreamOpB i = false := by upstream_guard

theorem addrAnyX_not_upstreamOp : ∀ i, Sim.AddrAny.S_addrAnyX i → upstreamOpB i = false := by upstream_guard

theorem vexA_not_upstreamOp : ∀ i, Sim.VexA.S_vexA i → upstreamOpB i = false := by upstream_guard

/-! Stage T2's batch at address size 32, one lemma per form group: `upstreamOpB` matches on the
operand's base for the `vmovaps`/`vmovdqa`/BMI2 forms (upstream operations), so those also split
`bo : Option Reg64`. -/

theorem a32_sseMovLoadA32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.SseMovLoadA32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_sseMovStoreA32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.SseMovStoreA32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_sseArithMA32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.SseArithMA32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_vexMovLoad32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.VexMovLoad32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_vexMovStore32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.VexMovStore32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_vpadddMXA32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.VpadddMXA32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_vpadddMYA32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.VpadddMYA32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_mulxM64A32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.MulxM64A32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_mulxM32A32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.MulxM32A32 i → upstreamOpB i = false := by
  upstream_guard

theorem a32_vexMovALoad32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.VexMovALoad32 i → upstreamOpB i = false := by
  upstream_guard
  all_goals (subst_vars; cases (‹Option Reg64›) <;> exact rfl)

theorem a32_vexMovAStore32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.VexMovAStore32 i → upstreamOpB i = false := by
  upstream_guard
  all_goals (subst_vars; cases (‹Option Reg64›) <;> exact rfl)

theorem a32_bmi2MA32_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.Bmi2MA32 i → upstreamOpB i = false := by
  rintro i (⟨d, c, bo, ix, e, rfl⟩ | ⟨d, c, bo, ix, e, rfl⟩ | ⟨d, c, bo, ix, e, rfl⟩ |
    ⟨d, c, bo, ix, e, rfl⟩ | ⟨d, c, bo, ix, e, rfl⟩ | ⟨d, c, bo, ix, e, rfl⟩ |
    ⟨d, bo, ix, e, v, rfl⟩ | ⟨d, bo, ix, e, v, rfl⟩) <;> cases bo <;> rfl

theorem addrAny32X_not_upstreamOp :
    ∀ i, Sim.AddrAny32X.S_addrAny32X i → upstreamOpB i = false := by
  intro i h
  unfold Sim.AddrAny32X.S_addrAny32X at h
  upstream_cases [
    a32_sseMovLoadA32_not_upstreamOp,
    a32_sseMovStoreA32_not_upstreamOp,
    a32_sseArithMA32_not_upstreamOp,
    a32_vexMovLoad32_not_upstreamOp,
    a32_vexMovStore32_not_upstreamOp,
    a32_vpadddMXA32_not_upstreamOp,
    a32_vpadddMYA32_not_upstreamOp,
    a32_mulxM64A32_not_upstreamOp,
    a32_mulxM32A32_not_upstreamOp,
    a32_vexMovALoad32_not_upstreamOp,
    a32_vexMovAStore32_not_upstreamOp,
    a32_bmi2MA32_not_upstreamOp]

/-- By hand rather than `upstream_guard`: its splitting does not reach the `Option.map` base of
`VexMovAStoreY32`. -/
theorem vexStoreY_not_upstreamOp : ∀ i, Sim.VexStoreY.S_vexStoreY i → upstreamOpB i = false := by
  rintro _ (⟨a, mA, rfl | rfl⟩ | ⟨a, mA, rfl | rfl⟩ | ⟨a, bo, ix, e, rfl | rfl⟩ |
    ⟨a, bo, ix, e, rfl | rfl⟩) <;> (try cases bo) <;> rfl

theorem C_not_upstreamOp : ∀ i, S_C i → upstreamOpB i = false := by
  intro i h
  unfold S_C at h
  upstream_cases [
    vex_not_upstreamOp,
    vexPadd_not_upstreamOp,
    mulx_not_upstreamOp,
    vexMem_not_upstreamOp,
    mulxMem_not_upstreamOp,
    vpadddMem_not_upstreamOp,
    bmi2_not_upstreamOp,
    addrAnyX_not_upstreamOp,
    vexA_not_upstreamOp, addrAny32X_not_upstreamOp,
    vexStoreY_not_upstreamOp]

end KrakenRefinement.Ext
