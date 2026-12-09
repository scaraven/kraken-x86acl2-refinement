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
and a Kraken run whose steps are not `False`: `sse_three_steps`, from `startSse` (rax = 5,
rbx = 2, xmm2 = 7, pc = directive 0), runs `add`, `movaps` and `movdqu` and reaches rax = 7 and
xmm3 = 7 (its low 128 bits) at directive 3. `headline_extX_sse_witness` applies `headline_extX`
to it: a model run of at least one step to a state `R`-related to a Kraken state with those
values. The run goes through the scalar `add` (an `S_ext` form, simulated under `Enc.encX` by
`instrSim_extX_scalar`) and two SSE moves.

The program dates from E10, when `S_C` was empty: it has no VEX form, and its SSE forms are
register-register, so no aligned memory operand is exercised. Later witnesses step through those:
`VexWitness.lean` (VEX register moves, `vzeroupper`), `SseMemWitness.lean` and
`VexMemWitness.lean` (aligned SSE memory operands and VEX memory operands),
`SseArithWitness.lean` (`paddd`, `pshufd`).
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

/-- The classifier rejects the neighbouring forms that are not in `S_extX`: SSE moves with a
rip-relative operand or at address size 32 (the moves with a base-register operand at address
size 64 joined at E13b), `paddd` with a rip-relative source and `pshufd` at address size 32
(their register forms and base-register memory forms at address size 64 joined at E14), VEX
moves and `vzeroupper`. -/
theorem extXB_rejects :
    [Instr.avx .W64 .W128 (.movups (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .int64 0⟩)),
     .avx .W32 .W128 (.movdqa (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.xmm .mm1))),
     .avx .W64 .W128 (.paddd (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .int64 0⟩)),
     .avx .W32 .W128 (.pshufd (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.int64 0)),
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

private theorem sse_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64))
      (.reg (.low .rbx .W64)))) : Directive) := rfl

private theorem sse_prog_1 :
    Host.prog[1]? = some (.instr (.avx .W64 .W128 (.movaps (.avx (.xmm .mm1))
      (.avx (.xmm .mm2)))) : Directive) := rfl

private theorem sse_prog_2 :
    Host.prog[2]? = some (.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm3))
      (.avx (.xmm .mm1)))) : Directive) := rfl

private theorem sse_next (k : Nat) (hk : k ≤ 2) :
    Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) =
      Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

private theorem sse_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel

/-- The start vector registers: xmm2 = 7, all others 0. -/
def sseZ0 : RegZmms := { zmm2 := (7#512 : BitVec 512) }

/-- The vector registers after `movaps xmm1, xmm2`. -/
def sseZ1 : RegZmms :=
  sseZ0.set512 .mm1 ((sseZ0.get512 .mm1).replaceLow ((sseZ0.get512 .mm2).take 128))

/-- The start general registers: rax = 5, rbx = 2, all others 0. -/
def sseRegs0 : Reg64s := (({} : Reg64s).set64 .rax 5#64).set64 .rbx 2#64

/-- The general registers after `add rax, rbx`. -/
def sseRegs1 : Reg64s := sseRegs0.set64 .rax (sseRegs0.get64 .rbx + sseRegs0.get64 .rax)

/-- Kraken's start state: rax = 5, rbx = 2, xmm2 = 7, at directive 0. -/
def startSse : MachineState := ⟨{ regs := sseRegs0, zmms := sseZ0 }, Host.addrOf 0⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem sse_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : MachineData)
    (hd : d.dmem = ∅) (k : Nat) (hk : k ≤ 4) :
    ∃ σ, R Enc.encX (fun _ => hintX0) ⟨d, Host.addrOf k⟩ σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne sse_encodableX
    (sseImage.codeConsistentX sse_noWrap _)
    (fun _ ha => absurd ha (by rw [hd]; exact Std.ExtHashMap.not_mem_empty))
    (sse_canonical k hk) (fun _ _ _ h => absurd h (by rw [hd]; exact Std.ExtHashMap.not_mem_empty))

/-- Kraken: from `startSse`, `add rax, rbx`, `movaps xmm1, xmm2`, `movdqu xmm3, xmm1` leave
rax = 7 and xmm3 = 7 in its low 128 bits, at directive 3. -/
theorem sse_three_steps :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 7#64 ∧
      (s.data.zmms.get512 .mm3).take 128 = 7#128 ∧ s.pc = Host.addrOf 3) startSse := by
  refine .step _ (fun s => s.data.regs = sseRegs1 ∧ s.data.zmms = sseZ0 ∧
    s.pc = Host.addrOf 1) ?_ fun s ⟨hr1, hz1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect sse_prog_0 rfl, add_instrEffect]
    refine ⟨⟨rfl, rfl, sse_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [sse_next 0 (by omega)]; exact sse_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (fun s => s.data.regs = sseRegs1 ∧ s.data.zmms = sseZ1 ∧
    s.pc = Host.addrOf 2) ?_ fun s ⟨hr2, hz2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect sse_prog_1 hp1,
      Sse.sseMov_instrEffect _ _ .mm1 .mm2 _ (.inr (.inl rfl))]
    refine ⟨⟨hr1, by rw [hz1]; rfl, sse_next 1 (by omega)⟩, ?_, ?_⟩
    · rw [sse_next 1 (by omega)]; exact sse_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]
      exact (by decide +kernel : Canonical (sseRegs1.get64 .rsp))
  refine .step _ (fun s => s.data.regs.get64 .rax = 7#64 ∧
    (s.data.zmms.get512 .mm3).take 128 = 7#128 ∧ s.pc = Host.addrOf 3) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect sse_prog_2 hp2,
    Sse.sseMov_instrEffect _ _ .mm3 .mm1 _ (.inr (.inr (.inl rfl)))]
  refine ⟨⟨by rw [hr2]; exact (by decide +kernel : sseRegs1.get64 .rax = 7#64),
    by rw [hz2]; exact (by decide +kernel : ((sseZ1.set512 .mm3 ((sseZ1.get512 .mm3).replaceLow
      ((sseZ1.get512 .mm1).take 128))).get512 .mm3).take 128 = 7#128),
    sse_next 2 (by omega)⟩, ?_, ?_⟩
  · rw [sse_next 2 (by omega)]; exact sse_canonical 3 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr2]
    exact (by decide +kernel : Canonical (sseRegs1.get64 .rsp))

end

/-- `headline_extX` on `sseHost` from `startSse`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 7 and xmm3 = 7 in its low 128 bits, at directive 3. -/
theorem headline_extX_sse_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := sseHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startSse σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 7#64 ∧
        (s'.data.zmms.get512 .mm3).take 128 = 7#128 ∧ s'.pc = Host.addrOf 3 ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := sseHost
  obtain ⟨σ, hR⟩ := sse_start_R hne startSse.data rfl 0 (by omega)
  obtain ⟨n, σ', s', hrun, ⟨hrax, hx, hpc⟩, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startSse σ _ sseHost_progIn sse_encodableX hR
      sse_three_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hrax, hx, hpc, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startSse σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hrax (by decide +kernel)

end KrakenRefinement.Ext
