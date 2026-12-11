import KrakenRefinement.Features.A
import KrakenRefinement.Features.BC
import KrakenRefinement.Features.D
import KrakenRefinement.Ext.BitCount
import KrakenRefinement.Ext.Adx

/-!
# The CPU features each proved instruction set needs

* `features_xmss`, `features_xmss3a20`: the original headline set `S_xmss` and its second
  generation `S_xmss3a20` need no feature beyond baseline x86-64;
* `features_A`, `features_B`, `features_sse`, `features_C`, `features_D`: upper bounds for the
  groups, from the per-batch lemmas `feat_<b>` (`Features/{A,BC,D}.lean`);
* `features_ext`, `features_extX`, `features_extM`: upper bounds for the sets of `headline_ext`,
  `headline_extX` and `headline_extM`;
* `features_C_low`, `features_extX_low`: smaller bounds under the hypothesis
  `usesHighVex i = false` (no VEX-form operation on registers 16-31), which holds for every
  instruction `Enc.encX` encodes (`usesHighVex_of_encodable`, `Features/Enc.lean`); `S_D` and
  `S_extM` need no such bound: under the hypothesis they need the same features (attained:
  `features_extM_low_attained`), so `features_D` and `features_extM` are their bounds;
* `features_ext_attained`, `features_extX_attained`, `features_extM_attained`,
  `features_extX_low_attained`, `features_extM_low_attained`: each feature of those five bounds is
  needed by some instruction of the set (with `usesHighVex i = false` for the `_low` ones), so no
  bound can drop a feature (`features_extM_low_attained` attains `features_extM`'s bound); `vpaddd_xmm16_extX` is the member that attains AVX512F/AVX512VL in
  `features_extX`. Since stage P5 these five cover every feature of their bounds except ADX
  (next item).
* stage P5 (round 4) added the batch `S_adx` (`adcx`, `adox`) to `S_A`, so ADX joined the bounds
  of `features_A`, `features_ext`, `features_extX`, `features_extX_low` and `features_extM`;
  `features_ext_adx_attained`, `features_extX_adx_attained`, `features_extX_low_adx_attained`,
  `features_extM_low_adx_attained` and `features_extM_adx_attained` are the attainment theorems
  for the grown bounds (the earlier
  `*_attained` theorems stay true and cover the features other than ADX); `adcx_ext_adx` is the
  member that needs ADX.
-/

namespace KrakenRefinement.Features

open KrakenRefinement KrakenRefinement.Sim KrakenRefinement.Ext KrakenRefinement.Manual

theorem feat_xmss3a20 : ∀ i, Programs3a20.S_xmss3a20 i → featuresNeeded i ⊆ [] := by
  feat_guard

/-- The leanXMSS programs' set `S_xmss` (of `headline`) needs no feature beyond x86-64. -/
theorem features_xmss : ∀ i, S_xmss i → featuresNeeded i = [] :=
  fun i h => List.subset_nil.mp (feat_xmss3a20 i (Programs3a20.S_xmss3a20_of_xmss h))

/-- `S_xmss3a20` (the leanXMSS second generation) needs no feature beyond x86-64. -/
theorem features_xmss3a20 : ∀ i, Programs3a20.S_xmss3a20 i → featuresNeeded i = [] :=
  fun i h => List.subset_nil.mp (feat_xmss3a20 i h)

theorem features_A : ∀ i, S_A i → featuresNeeded i ⊆ [.bmi1, .lzcnt, .popcnt, .adx] := by
  intro i h
  unfold S_A at h
  feat_cases [
    feat_unary2,
    feat_shift2,
    feat_extMisc,
    feat_aluCarry,
    feat_reg32,
    feat_narrow,
    feat_narrowRI,
    feat_bt,
    feat_memSrc,
    feat_memIx,
    feat_bts,
    feat_bts16,
    feat_narrowShift,
    feat_narrowCarry,
    feat_narrowMul,
    feat_narrowImul,
    feat_bitCount,
    feat_rmwAlu,
    feat_rmwCarry,
    feat_rmwUnary,
    feat_rmwShift,
    feat_rmwShiftN,
    feat_rmwShxd,
    feat_addrAny,
    feat_xchg,
    feat_t3,
    feat_t4Mul,
    feat_t4Shxd16,
    feat_t4Shxd16M,
    feat_t4BtcM,
    feat_rmwAny,
    feat_rmwAny32,
    feat_bitCountAny32,
    feat_p1,
    feat_p1a32,
    feat_p2BtcMR,
    feat_adx,
    feat_rmwShiftNAll]

theorem features_B : ∀ i, S_B i → featuresNeeded i ⊆ [] := by
  intro i h
  unfold S_B at h
  feat_cases [
    feat_rot816,
    feat_addr32,
    feat_string,
    feat_rot816X]

theorem features_sse : ∀ i, Sse.S_sse i → featuresNeeded i ⊆ [] := feat_sse

/-- `S_C` needs at most BMI2, AVX, AVX2, and AVX512F/AVX512VL for an EVEX-only register. -/
theorem features_C :
    ∀ i, S_C i → featuresNeeded i ⊆ [.bmi2, .avx, .avx2, .avx512f, .avx512vl] := by
  intro i h
  unfold S_C at h
  feat_cases [
    feat_vex,
    feat_vexPadd,
    feat_mulx,
    feat_vexMem,
    feat_mulxMem,
    feat_vpadddMem,
    feat_bmi2,
    feat_addrAnyX,
    feat_vexA,
    feat_addrAny32X,
    feat_vexStoreY]

/-- With no VEX-form operation on registers 16-31, `S_C` needs at most BMI2, AVX and AVX2. -/
theorem features_C_low :
    ∀ i, S_C i → usesHighVex i = false → featuresNeeded i ⊆ [.bmi2, .avx, .avx2] := by
  intro i h hl
  unfold S_C at h
  feat_cases [
    feat_vex_low,
    feat_vexPadd_low,
    feat_mulx,
    feat_vexMem_low,
    feat_mulxMem,
    feat_vpadddMem_low,
    feat_bmi2,
    feat_addrAnyX_low,
    feat_vexA_low,
    feat_addrAny32X_low,
    feat_vexStoreY_low]

/-- `S_D` needs at most AVX, AVX2, SSSE3, SSE4.1, SHA, AVX512F and AVX512VL. -/
theorem features_D :
    ∀ i, S_D i → featuresNeeded i ⊆
      [.avx, .avx2, .ssse3, .sse41, .sha, .avx512f, .avx512vl] := by
  intro i h
  unfold S_D at h
  feat_cases [
    feat_vexPsrldRI,
    feat_vexMovqRR,
    feat_vexMovGpr,
    feat_sseShufRR,
    feat_shaRR,
    feat_evexMovRR,
    feat_evexProrRI,
    feat_evexPsrldZ,
    feat_evexTernRRI,
    feat_sseShufM,
    feat_shaM,
    feat_vexMovMem,
    feat_evexMovMem,
    feat_evexArithMem]

/-- The set of `headline_ext` needs at most BMI1 (`tzcnt`), LZCNT, POPCNT and ADX (`adcx`,
`adox`). -/
theorem features_ext : ∀ i, S_ext i → featuresNeeded i ⊆ [.bmi1, .lzcnt, .popcnt, .adx] := by
  intro i h
  unfold S_ext at h
  feat_cases [feat_xmss3a20, features_A, features_B]

/-- The set of `headline_extX` needs at most BMI1, LZCNT, POPCNT, BMI2, AVX, AVX2 and ADX, and
AVX512F/AVX512VL for an instruction with a vector register among 16-31. -/
theorem features_extX :
    ∀ i, S_extX i →
      featuresNeeded i ⊆
        [.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .avx512f, .avx512vl, .adx] := by
  intro i h
  unfold S_extX at h
  feat_cases [features_ext, features_sse, features_C]

/-- With no VEX-form operation on registers 16-31 (every instruction `Enc.encX` encodes:
`usesHighVex_of_encodable`), the set of `headline_extX` needs at most BMI1, LZCNT, POPCNT, BMI2,
AVX, AVX2 and ADX. -/
theorem features_extX_low :
    ∀ i, S_extX i → usesHighVex i = false →
      featuresNeeded i ⊆ [.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .adx] := by
  intro i h hl
  unfold S_extX at h
  feat_cases [features_ext, features_sse, features_C_low]

/-- The set of `headline_extM` needs at most every feature here. -/
theorem features_extM :
    ∀ i, S_extM i → featuresNeeded i ⊆
      [.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .ssse3, .sse41, .sha, .avx512f, .avx512vl,
        .adx] := by
  intro i h
  unfold S_extM at h
  feat_cases [features_extX, features_D]

/-- Every feature of `features_ext`'s bound other than ADX is needed by an instruction of `S_ext`
(ADX: `features_ext_adx_attained`). -/
theorem features_ext_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt], ∃ i, S_ext i ∧ f ∈ featuresNeeded i := by
  have h := fun i hi => bitCount_le_ext i (BitCount.Classify.bitCountB_sound (i := i) hi)
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨_, h (.regular .W64 .W64 (.tzcnt (.low .rax .W64) (.reg (.low .rcx .W64)))) rfl,
      by decide⟩,
    ⟨_, h (.regular .W64 .W64 (.lzcnt (.low .rbx .W64) (.reg (.low .r15 .W64)))) rfl, by decide⟩,
    ⟨_, h (.regular .W64 .W64 (.popcnt (.low .r10 .W64) (.reg (.low .r11 .W64)))) rfl,
      by decide⟩⟩

/-- Every feature of `features_extX_low`'s bound other than ADX is needed by an instruction of
`S_extX` with `usesHighVex i = false` (ADX: `features_extX_low_adx_attained`). -/
theorem features_extX_low_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2],
      ∃ i, S_extX i ∧ usesHighVex i = false ∧ f ∈ featuresNeeded i := by
  intro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  have h := fun i hi =>
    ext_le_extX i (bitCount_le_ext i (BitCount.Classify.bitCountB_sound (i := i) hi))
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, h (.regular .W64 .W64 (.tzcnt (.low .rax .W64) (.reg (.low .rcx .W64)))) rfl, rfl,
      by decide⟩
  · exact ⟨_, h (.regular .W64 .W64 (.lzcnt (.low .rbx .W64) (.reg (.low .r15 .W64)))) rfl, rfl,
      by decide⟩
  · exact ⟨_, h (.regular .W64 .W64 (.popcnt (.low .r10 .W64) (.reg (.low .r11 .W64)))) rfl, rfl,
      by decide⟩
  · refine ⟨.regular .W64 .W64 (.mulx (.low .rax .W64) (.low .rbx .W64) (.reg (.low .rcx .W64))),
      ?_, rfl, by decide⟩
    have h := Vex.mulxB_sound (i := .regular .W64 .W64 (.mulx (.low .rax .W64) (.low .rbx .W64)
      (.reg (.low .rcx .W64)))) rfl
    simp only [S_extX, S_C, h, true_or, or_true]
  · refine ⟨.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.avx (.xmm .mm1))), ?_, rfl, by decide⟩
    have h := Vex.vexB_sound (i := .avx .W64 .W128 (.vmovups (.avx (.xmm .mm0))
      (.avx (.xmm .mm1)))) rfl
    simp only [S_extX, S_C, h, true_or, or_true]
  · refine ⟨.avx .W64 .W256 (.vpaddd (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2))),
      ?_, rfl, by decide⟩
    have h := Vex.vexPaddB_sound (i := .avx .W64 .W256 (.vpaddd (.avx (.ymm .mm0))
      (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))) rfl
    simp only [S_extX, S_C, h, true_or, or_true]

/-- `vpaddd xmm16, xmm1, xmm2` is in `S_extX` and needs AVX512F and AVX512VL (GNU as encodes it
with EVEX). -/
theorem vpaddd_xmm16_extX :
    S_extX (.avx .W64 .W128 (.vpaddd (.avx (.xmm .mm16)) (.avx (.xmm .mm1)) (.avx (.xmm .mm2))))
      ∧ featuresNeeded
        (.avx .W64 .W128 (.vpaddd (.avx (.xmm .mm16)) (.avx (.xmm .mm1)) (.avx (.xmm .mm2))))
        = [.avx512f, .avx512vl] := by
  refine ⟨?_, rfl⟩
  have h := Vex.vexPaddB_sound (i := .avx .W64 .W128 (.vpaddd (.avx (.xmm .mm16))
    (.avx (.xmm .mm1)) (.avx (.xmm .mm2)))) rfl
  simp only [S_extX, S_C, h, true_or, or_true]

/-- Every feature of `features_extX`'s bound other than ADX is needed by an instruction of
`S_extX` (ADX: `features_extX_adx_attained`). -/
theorem features_extX_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .avx512f, .avx512vl],
      ∃ i, S_extX i ∧ f ∈ featuresNeeded i := by
  intro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  have hL : f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2] →
      ∃ i, S_extX i ∧ f ∈ featuresNeeded i := fun h => by
    obtain ⟨i, hi, -, hf⟩ := features_extX_low_attained f h
    exact ⟨i, hi, hf⟩
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 · exact hL (by decide)
  all_goals exact ⟨_, vpaddd_xmm16_extX.1, by rw [vpaddd_xmm16_extX.2]; decide⟩

/-- Every feature of `features_extM`'s bound other than ADX is needed by an instruction of
`S_extM` with `usesHighVex i = false`, so the hypothesis does not shrink that bound (ADX:
`features_extM_low_adx_attained`). -/
theorem features_extM_low_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .ssse3, .sse41, .sha, .avx512f,
      .avx512vl], ∃ i, S_extM i ∧ usesHighVex i = false ∧ f ∈ featuresNeeded i := by
  intro f hf
  have hX : f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2] →
      ∃ i, S_extM i ∧ usesHighVex i = false ∧ f ∈ featuresNeeded i := fun h => by
    obtain ⟨i, hi, hl, hf⟩ := features_extX_low_attained f h
    exact ⟨i, extX_le_extM i hi, hl, hf⟩
  have hD : ∀ i, dB i = true → usesHighVex i = false → f ∈ featuresNeeded i →
      ∃ i, S_extM i ∧ usesHighVex i = false ∧ f ∈ featuresNeeded i :=
    fun i hi hl hf => ⟨i, D_le_extM i (dB_sound hi), hl, hf⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 · exact hX (by decide)
  · exact hD (.avx .W64 .W128 (.pshufb (.avx (.xmm .mm0)) (.avx (.xmm .mm1)))) rfl rfl
      (by decide)
  · exact hD (.avx .W64 .W128 (.pblendw (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.int64 3))) rfl
      rfl (by decide)
  · exact hD (.avx .W64 .W128 (.sha256msg1 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)))) rfl rfl
      (by decide)
  · exact hD (.avx .W64 .W512 (.vprord (.avx (.zmm .mm0)) (.avx (.zmm .mm1)) (.int64 3))) rfl
      rfl (by decide)
  · exact hD (.avx .W64 .W128 (.vprord (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.int64 3))) rfl
      rfl (by decide)

/-- Every feature of `features_extM`'s bound other than ADX is needed by an instruction of
`S_extM` (ADX: `features_extM_adx_attained`). -/
theorem features_extM_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .ssse3, .sse41, .sha, .avx512f,
      .avx512vl], ∃ i, S_extM i ∧ f ∈ featuresNeeded i := fun f hf => by
  obtain ⟨i, hi, -, hf⟩ := features_extM_low_attained f hf
  exact ⟨i, hi, hf⟩

/-- `adcx rax, rbx`: in `S_ext` (batch `S_adx`, stage P5), no vector register, needs ADX. -/
theorem adcx_ext_adx :
    S_ext (.regular .W64 .W64 (.adcx (.low .rax .W64) (.reg (.low .rbx .W64)))) ∧
      usesHighVex (.regular .W64 .W64 (.adcx (.low .rax .W64) (.reg (.low .rbx .W64)))) = false ∧
      featuresNeeded (.regular .W64 .W64 (.adcx (.low .rax .W64) (.reg (.low .rbx .W64)))) =
        [.adx] :=
  ⟨adx_le_ext _ (Sim.Adx.Classify.adxB_sound rfl), rfl, rfl⟩

/-- Every feature of `features_ext`'s bound, ADX included, is needed by an instruction of
`S_ext`. -/
theorem features_ext_adx_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .adx], ∃ i, S_ext i ∧ f ∈ featuresNeeded i := by
  intro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  iterate 3 · exact features_ext_attained _ (by decide)
  exact ⟨_, adcx_ext_adx.1, by rw [adcx_ext_adx.2.2]; decide⟩

/-- Every feature of `features_extX_low`'s bound, ADX included, is needed by an instruction of
`S_extX` with `usesHighVex i = false`. -/
theorem features_extX_low_adx_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .adx],
      ∃ i, S_extX i ∧ usesHighVex i = false ∧ f ∈ featuresNeeded i := by
  intro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 · exact features_extX_low_attained _ (by decide)
  exact ⟨_, ext_le_extX _ adcx_ext_adx.1, adcx_ext_adx.2.1, by rw [adcx_ext_adx.2.2]; decide⟩

/-- Every feature of `features_extX`'s bound, ADX included, is needed by an instruction of
`S_extX`. -/
theorem features_extX_adx_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .avx512f, .avx512vl, .adx],
      ∃ i, S_extX i ∧ f ∈ featuresNeeded i := by
  intro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 8 · exact features_extX_attained _ (by decide)
  exact ⟨_, ext_le_extX _ adcx_ext_adx.1, by rw [adcx_ext_adx.2.2]; decide⟩

/-- Every feature of `features_extM`'s bound, ADX included, is needed by an instruction of
`S_extM` with `usesHighVex i = false`. -/
theorem features_extM_low_adx_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .ssse3, .sse41, .sha, .avx512f,
      .avx512vl, .adx], ∃ i, S_extM i ∧ usesHighVex i = false ∧ f ∈ featuresNeeded i := by
  intro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 11 · exact features_extM_low_attained _ (by decide)
  exact ⟨_, extX_le_extM _ (ext_le_extX _ adcx_ext_adx.1), adcx_ext_adx.2.1,
    by rw [adcx_ext_adx.2.2]; decide⟩

/-- Every feature of `features_extM`'s bound, ADX included, is needed by an instruction of
`S_extM`. -/
theorem features_extM_adx_attained :
    ∀ f ∈ [Feature.bmi1, .lzcnt, .popcnt, .bmi2, .avx, .avx2, .ssse3, .sse41, .sha, .avx512f,
      .avx512vl, .adx], ∃ i, S_extM i ∧ f ∈ featuresNeeded i := fun f hf => by
  obtain ⟨i, hi, -, hf⟩ := features_extM_low_adx_attained f hf
  exact ⟨i, hi, hf⟩

end KrakenRefinement.Features
