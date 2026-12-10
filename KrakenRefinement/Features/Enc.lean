import KrakenRefinement.Features.Sets
import KrakenRefinement.Glue.EncTransfer

/-!
# Every instruction `Enc.encX` encodes has `usesHighVex i = false`

`Enc.encX` (`Encoder/Vex.lean`) encodes a VEX-form operation only with registers 0-15
(`Enc.vecNum` is `none` for 16-31 and for zmm), and its EVEX forms are for operations whose
features do not depend on the register numbers. So the hypothesis `usesHighVex i = false` of the
`_low` bounds (`Features/Sets.lean`) holds for every instruction of an `Encodable` program:
`usesHighVex_of_encodable`. `vmovdqa32_zmm31_extM_low` shows an EVEX member of `S_extM` on
registers 16-31 that satisfies the hypothesis.
-/

namespace KrakenRefinement.Features

open KrakenRefinement KrakenRefinement.Manual

/-! ## Proof helpers -/

private theorem vecNum_of_high {w : AvxWidth} {r : AvxReg w} (h : avxRegHigh r = true) :
    Enc.vecNum r = none := by
  cases r <;> rename_i m <;> cases m <;> simp_all [Enc.vecNum, Enc.mmNum, avxRegHigh, RegMm.isHigh]

private theorem vexMove_high {pp : Nat} {ld st : UInt8} {w : AvxWidth} {aw : Width} {h : Enc.HintX}
    {d s : AvxRegOrMem w} {fs} (he : Enc.vexMove pp ld st aw h d s = some fs) :
    (vexWidth w && (avxRmHigh d || avxRmHigh s)) = false := by
  cases d <;> cases s <;> rename_i a b
  all_goals first
    | (cases ha : avxRegHigh a <;> cases hb : avxRegHigh b <;>
        simp_all [Enc.vexMove, avxRmHigh, vecNum_of_high] <;> split at he <;>
        simp_all [vecNum_of_high])
    | (cases ha : avxRegHigh a <;> simp_all [Enc.vexMove, avxRmHigh, vecNum_of_high])
    | (cases hb : avxRegHigh b <;> simp_all [Enc.vexMove, avxRmHigh, vecNum_of_high])
    | simp_all [avxRmHigh]

/-! ## Load-bearing lemmas -/

/-- An operation `Enc.avxForms` gives forms for has no VEX form on registers 16-31. -/
theorem avxOpHighVex_of_avxForms {w : AvxWidth} {aw : Width} {h : Enc.HintX}
    {op : AvxOperation w} {fs} (he : Enc.avxForms aw h op = some fs) : avxOpHighVex op = false := by
  cases op with
  | vmovups d s | vmovaps d s | vmovdqa d s | vmovdqu d s => exact vexMove_high he
  | vpaddd d s₁ s₂ =>
    cases d <;> cases s₁ <;> cases s₂ <;> rename_i a b c <;>
      simp only [avxOpHighVex, avxRmHigh, Enc.avxForms] at he ⊢
    all_goals first
      | rfl
      | (simp at he; done)
      | (cases ha : avxRegHigh a <;> cases hb : avxRegHigh b <;>
          simp_all [vecNum_of_high] <;> try (cases hc : avxRegHigh c <;> split at he <;>
          simp_all [vecNum_of_high]))
  | vpsrld d s i =>
    cases d <;> cases s <;> rename_i a b <;>
      simp only [avxOpHighVex, avxRmHigh, Enc.avxForms, Enc.u2Forms] at he ⊢
    all_goals first
      | rfl
      | (cases w <;> simp at he <;> done)
      | (cases w <;> cases ha : avxRegHigh a <;> cases hb : avxRegHigh b <;>
          simp_all [vecNum_of_high, vexWidth])
  | vmovIn n d s =>
    cases w <;> cases n <;> cases s <;> cases ha : avxRegHigh d <;>
      simp_all [avxOpHighVex, Enc.avxForms, Enc.u2Forms, vecNum_of_high]
  | vmovOut n d s =>
    cases w <;> cases n <;> cases d <;> cases ha : avxRegHigh s <;>
      simp_all [avxOpHighVex, Enc.avxForms, Enc.u2Forms, vecNum_of_high]
  | vmovq a b =>
    cases w <;> cases ha : avxRegHigh a <;> cases hb : avxRegHigh b <;>
      simp_all [avxOpHighVex, Enc.avxForms, Enc.u2Forms, vecNum_of_high]
  | _ => rfl

/-- An instruction `Enc.encodeX` encodes has `usesHighVex i = false`. -/
theorem usesHighVex_of_encodeX {L : Kraken.Labels} {addr : Int64} {size : Nat} {h : Enc.HintX}
    {i : Instr} {bs : List UInt8} (he : Enc.encodeX L addr size h i = some bs) :
    usesHighVex i = false := by
  cases i with
  | regular => rfl
  | avx aw w op =>
    simp only [Enc.encodeX, Enc.encodeAtX, Enc.isVexB, ite_true, Enc.encodeAtVex] at he
    split at he
    · rename_i bs' hb
      obtain ⟨fs, hfs, -⟩ := Option.bind_eq_some_iff.mp hb
      exact avxOpHighVex_of_avxForms hfs
    · simp at he

/-- Every instruction of a program `Encodable` under `Enc.encX` has `usesHighVex i = false`, so
the `_low` feature bounds apply to it. -/
theorem usesHighVex_of_encodable [Host] {hints : Nat → Enc.encX.Hint}
    (he : Encodable Enc.encX hints) {k : Nat} {i : Instr}
    (hk : Host.prog[k]? = some (.instr i : Directive)) : usesHighVex i = false := by
  obtain ⟨bs, hbs, -⟩ := he.1 k i hk
  exact usesHighVex_of_encodeX hbs

/-- `vmovdqa32 zmm31, zmm31` (EVEX, encoded by `Enc.encX`) is in `S_extM`, has
`usesHighVex = false`, and needs AVX512F: an EVEX member on 16-31 satisfies the hypothesis. -/
theorem vmovdqa32_zmm31_extM_low :
    S_extM (.avx .W64 .W512 (.vmovdqa32 (.avx (.zmm .mm31)) (.avx (.zmm .mm31)))) ∧
      usesHighVex (.avx .W64 .W512 (.vmovdqa32 (.avx (.zmm .mm31)) (.avx (.zmm .mm31)))) = false ∧
      featuresNeeded (.avx .W64 .W512 (.vmovdqa32 (.avx (.zmm .mm31)) (.avx (.zmm .mm31))))
        = [.avx512f] :=
  ⟨D_le_extM _ (dB_sound rfl), rfl, rfl⟩

end KrakenRefinement.Features
