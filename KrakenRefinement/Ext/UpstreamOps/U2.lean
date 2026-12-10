import KrakenRefinement.Ext.UpstreamOps.BC

/-!
# Stage U2: no operation with hand-written semantics is in `S_extX`

`u2OpB` marks the `.avx` operations whose register forms stage U2 gave hand-written SDM
semantics (`Manual/`) and whose encoder arms it added to `Enc.encX`: `pshufb`, `palignr`,
`pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2`, `vmovIn`, `vmovOut`, `vmovq`, `vmovdqu32`,
`vmovdqa32`, `vprord`, `vpsrld`, `vpternlogd`. `not_extX_u2_ops`: no instruction of `S_extX` has
one of these operations, at any width, address size or operand, so the new encoder arms change
the bytes of no program `headline_extX` speaks about. The scalar part is `ext_not_vex`; the SSE
and VEX batches are checked one by one with `upstream_guard`, after `split_or_hyps` splits the
disjunction whatever its length, so a batch appended to `S_sse` or `S_C` needs no edit here (if it
admits one of these operations, the proof fails).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim

/-- The operations with stage-U2 manual semantics. -/
def u2OpB : Instr → Bool
  | .avx _ _ (.pshufb ..) | .avx _ _ (.palignr ..) | .avx _ _ (.pblendw ..)
  | .avx _ _ (.sha256rnds2 ..) | .avx _ _ (.sha256msg1 ..) | .avx _ _ (.sha256msg2 ..)
  | .avx _ _ (.vmovIn ..) | .avx _ _ (.vmovOut ..) | .avx _ _ (.vmovq ..)
  | .avx _ _ (.vmovdqu32 ..) | .avx _ _ (.vmovdqa32 ..) | .avx _ _ (.vprord ..)
  | .avx _ _ (.vpsrld ..) | .avx _ _ (.vpternlogd ..) => true
  | _ => false

theorem isVexB_of_u2OpB : ∀ i, u2OpB i = true → Enc.isVexB i = true := by
  intro i h
  cases i with
  | regular => simp [u2OpB] at h
  | avx => rfl

theorem sse_not_u2Op' : ∀ i, Sim.Sse.S_sse i → u2OpB i = false := by
  intro i h
  unfold Sim.Sse.S_sse at h
  split_or_hyps <;> revert i <;> upstream_guard

theorem C_not_u2Op : ∀ i, S_C i → u2OpB i = false := by
  intro i h
  unfold S_C at h
  split_or_hyps <;> revert i <;> upstream_guard

theorem extX_not_u2Op : ∀ i, S_extX i → u2OpB i = false := by
  intro i h
  rcases h with h | h | h
  · cases hb : u2OpB i
    · rfl
    · exact absurd (isVexB_of_u2OpB i hb) (ext_not_vex i h)
  · exact sse_not_u2Op' i h
  · exact C_not_u2Op i h

/-- No operation with stage-U2 manual semantics is in `S_extX`. -/
theorem not_extX_u2_ops (aw : Width) (v : AvxWidth) :
    (∀ d s, ¬ S_extX (.avx aw v (.pshufb d s))) ∧
    (∀ d s e, ¬ S_extX (.avx aw v (.palignr d s e))) ∧
    (∀ d s e, ¬ S_extX (.avx aw v (.pblendw d s e))) ∧
    (∀ d s, ¬ S_extX (.avx aw v (.sha256rnds2 d s))) ∧
    (∀ d s, ¬ S_extX (.avx aw v (.sha256msg1 d s))) ∧
    (∀ d s, ¬ S_extX (.avx aw v (.sha256msg2 d s))) ∧
    (∀ n d s, ¬ S_extX (.avx aw v (.vmovIn n d s))) ∧
    (∀ n d s, ¬ S_extX (.avx aw v (.vmovOut n d s))) ∧
    (∀ d s, ¬ S_extX (.avx aw v (.vmovq d s))) ∧
    (∀ d s, ¬ S_extX (.avx aw v (.vmovdqu32 d s))) ∧
    (∀ d s, ¬ S_extX (.avx aw v (.vmovdqa32 d s))) ∧
    (∀ d s e, ¬ S_extX (.avx aw v (.vprord d s e))) ∧
    (∀ d s e, ¬ S_extX (.avx aw v (.vpsrld d s e))) ∧
    (∀ d b c e, ¬ S_extX (.avx aw v (.vpternlogd d b c e))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intros; intro h; exact absurd (extX_not_u2Op _ h) (by simp [u2OpB]))

end KrakenRefinement.Ext
