import KrakenRefinement.HeadlineExtX
import KrakenRefinement.Ext.LayoutX

/-!
# Stage E10: non-vacuity of `headline_extX` through a legacy SSE form (EXTEND-ABC §2.3 (5))

`sseHost` lays out `sseProg`, a program mixing scalar and SSE instructions, at 0x401000 with the
bytes `Enc.encX` emits under the default hint (`sseImage_checkX`, by kernel evaluation):

```
0x401000  48 01 d8      add rax, rbx
0x401003  0f 28 ca      movaps xmm1, xmm2
0x401006  f3 0f 6f d9   movdqu xmm3, xmm1
0x40100a  c3            ret
```

Every premise of `headline_extX` holds on it: `ProgIn S_extX` (`sseProg_progIn`, from the
classifier `extXB`), `Encodable Enc.encX` (`sse_encodableX`), `R` for the start state (`rTotal`),
and a Kraken run whose step is not `False`: `movaps_first_step`, from `startMovaps` (xmm2 = 7,
pc = directive 1), one step of `movaps xmm1, xmm2` gives xmm1 = 7 (its low 128 bits) at
directive 2. `headline_extX_movaps_witness` applies `headline_extX` to it: a model run of at
least one step to a state `R`-related to a Kraken state with that value.

No VEX form is in `S_extX` at E10 (`S_C` is empty), so the program has none.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- Classifier for `S_extX`: the `S_xmss` classifier or the `S_sse` one. -/
def extXB (i : Instr) : Bool := xmssB i || Sse.sseB i

theorem extXB_sound {i : Instr} (h : extXB i = true) : S_extX i := by
  simp only [extXB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ext_le_extX i (xmss3a20_le_ext i (Or.inl (xmssB_sound h)))
  · exact Or.inr (Or.inl (Sse.sseB_sound h))

/-- A scalar `add`, two SSE moves and `ret`. -/
def sseProg : Program :=
  [.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.reg (.low .rbx .W64)))),
   .instr (.avx .W64 .W128 (.movaps (.avx (.xmm .mm1)) (.avx (.xmm .mm2)))),
   .instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm3)) (.avx (.xmm .mm1)))),
   .instr (.regular .W64 .W64 .ret)]

theorem sseProg_classified : allInstrs extXB sseProg = true := by decide +kernel

/-- The classifier rejects the neighbouring forms that are not in `S_extX` at E10: SSE moves with
a memory operand, `paddd`, `pshufd`, VEX moves and `vzeroupper`. -/
theorem extXB_rejects :
    [Instr.avx .W64 .W128 (.movups (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.movdqa (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W128 (.paddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2))),
     .avx .W64 .W128 (.pshufd (.avx (.xmm .mm1)) (.avx (.xmm .mm2)) (.int64 0)),
     .avx .W64 .W128 (.vmovdqu (.avx (.xmm .mm1)) (.avx (.xmm .mm2))),
     .avx .W64 .W256 (.vmovups (.avx (.ymm .mm1)) (.avx (.ymm .mm2))),
     .avx .W64 .W128 .vzeroupper].all (fun i => !extXB i) = true := by decide +kernel

theorem sseProg_progIn : ProgIn S_extX sseProg :=
  progIn_of_all (fun _ => extXB_sound) sseProg_classified

/-- The bytes of each directive of `sseProg` under `Enc.encX` and the default hint. -/
def sseBytes : List (List Nat) :=
  [[0x48, 0x01, 0xD8], [0x0F, 0x28, 0xCA], [0xF3, 0x0F, 0x6F, 0xD9], [0xC3]]

/-- `sseProg` at 0x401000, no GOT. -/
def sseImage : Image := ⟨0x401000, sseProg, sseBytes, []⟩

theorem sse_noWrap : sseImage.NoWrap := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem sseImage_checkX : sseImage.checkX = true := by decide +kernel

/-- The `Host` of `sseProg`. -/
@[instance_reducible] def sseHost : Host := sseImage.host sse_noWrap

section
attribute [local instance] sseHost

theorem sse_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  sseImage.encodableX sse_noWrap sseImage_checkX

theorem sseHost_progIn : ProgIn S_extX Host.prog := sseProg_progIn

private theorem sse_prog_1 :
    Host.prog[1]? = some (.instr (.avx .W64 .W128 (.movaps (.avx (.xmm .mm1))
      (.avx (.xmm .mm2)))) : Directive) := rfl

private theorem sse_next_1 :
    Host.addrOf 1 + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr 1) = Host.addrOf 2 := by
  simp only [Image.host_addrOf]; decide +kernel

private theorem sse_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel

/-- Kraken's start state for the `movaps` run: xmm2 = 7, at directive 1. -/
def startMovaps : MachineState := ⟨{ zmms := { zmm2 := (7#512 : BitVec 512) } }, Host.addrOf 1⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem sse_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : MachineData)
    (hd : d.dmem = ∅) (k : Nat) (hk : k ≤ 4) :
    ∃ σ, R Enc.encX (fun _ => hintX0) ⟨d, Host.addrOf k⟩ σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne sse_encodableX
    (sseImage.codeConsistentX sse_noWrap _)
    (fun _ ha => absurd ha (by rw [hd]; exact Std.ExtHashMap.not_mem_empty))
    (sse_canonical k hk) (fun _ _ _ h => absurd h (by rw [hd]; exact Std.ExtHashMap.not_mem_empty))

/-- Kraken: one step of `movaps xmm1, xmm2` from xmm2 = 7. -/
theorem movaps_first_step :
    Eventually step1C (fun s => (s.data.zmms.get512 .mm1).take 128 = 7#128 ∧
      s.pc = Host.addrOf 2) startMovaps := by
  refine .step _ (fun s => (s.data.zmms.get512 .mm1).take 128 = 7#128 ∧ s.pc = Host.addrOf 2)
    ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect sse_prog_1 rfl,
    Sse.sseMov_instrEffect _ _ .mm1 .mm2 _ (.inr (.inl rfl))]
  refine ⟨⟨?_, sse_next_1⟩, ?_, ?_⟩
  · decide +kernel
  · rw [sse_next_1]; exact sse_canonical 2 (by omega)
  · decide +kernel

end

/-- `headline_extX` on `sseHost` from `startMovaps`: a model run of at least one step to a state
`R`-related to a Kraken state whose xmm1 holds 7 in its low 128 bits, at directive 2. -/
theorem headline_extX_movaps_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := sseHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startMovaps σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ (s'.data.zmms.get512 .mm1).take 128 = 7#128 ∧
        s'.pc = Host.addrOf 2 ∧ R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := sseHost
  obtain ⟨σ, hR⟩ := sse_start_R hne { zmms := { zmm2 := (7#512 : BitVec 512) } } rfl 1 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hx, hpc⟩, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startMovaps σ _ sseHost_progIn sse_encodableX hR
      movaps_first_step
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startMovaps σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hx (by decide +kernel)

end KrakenRefinement.Ext
