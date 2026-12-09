import KrakenRefinement.Ext.SseWitness

/-!
# Stage E12: non-vacuity of `headline_extX` through VEX forms (EXTEND-ABC §2.3 (5))

`vexHost` lays out `vexProg` at 0x401000 with the bytes `Enc.encX` emits under the default hint
(`vexImage_checkX`, by kernel evaluation):

```
0x401000  48 01 d8      add rax, rbx
0x401003  c5 fe 6f ca   vmovdqu ymm1, ymm2
0x401007  c5 f8 77      vzeroupper
0x40100a  c3            ret
```

Every premise of `headline_extX` holds on it: `ProgIn S_extX` (`vexProg_progIn`, from the
classifier `extXVB`), `Encodable Enc.encX` (`vex_encodableX`), `R` for the start state (`rTotal`),
and a Kraken run whose steps are not `False`: `vex_three_steps`, from `startVex` (rax = 5,
rbx = 2, zmm2 = 2^200 + 7, pc = directive 0), runs `add`, `vmovdqu` and `vzeroupper` and reaches
rax = 7 and zmm1 = 7 at directive 3 (bit 200 is copied by the 256-bit move and cleared by
`vzeroupper`). `headline_extX_vex_witness` applies `headline_extX` to it. The final value alone
would also follow from a 128-bit move, so `vex_two_steps` and `headline_extX_vex_witness_move`
stop after the move, at zmm1 = 2^200 + 7: together the two witnesses observe the 256-bit width of
the move and the clearing by `vzeroupper`.

The program dates from E12, before the A-SSE memory forms (`SseMovLoad`, `SseMovStore`) landed
in E13b, so it has no aligned legacy SSE memory form (§2.3 (5)); `SseMemWitness.lean` steps
through one.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- Classifier for `S_extX`: the `S_xmss` classifier, the `S_sse` one or the `S_vex` one. -/
def extXVB (i : Instr) : Bool := xmssB i || Sse.sseB i || Vex.vexB i

theorem extXVB_sound {i : Instr} (h : extXVB i = true) : S_extX i := by
  simp only [extXVB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact ext_le_extX i (xmss3a20_le_ext i (Or.inl (xmssB_sound h)))
  · exact Or.inr (Or.inl (Sse.sseB_sound h))
  · have h := Vex.vexB_sound h
    simp only [S_extX, S_C, h, true_or, or_true]

/-- A scalar `add`, a 256-bit VEX move, `vzeroupper` and `ret`. -/
def vexProg : Program :=
  [.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.reg (.low .rbx .W64)))),
   .instr (.avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))),
   .instr (.avx .W64 .W128 .vzeroupper),
   .instr (.regular .W64 .W64 .ret)]

theorem vexProg_classified : allInstrs extXVB vexProg = true := by decide +kernel

/-- The classifier accepts the landed VEX forms and rejects the neighbouring forms outside
`S_vex`: VEX moves with a memory operand (both directions, both widths), `vpaddd`, `mulx` (the
last two are in `S_extX`, classified by `extXCB` in `Ext/VexCWitness.lean`). -/
theorem extXVB_cases :
    [Instr.avx .W64 .W128 (.vmovups (.avx (.xmm .mm1)) (.avx (.xmm .mm9))),
     .avx .W64 .W128 (.vmovdqu (.avx (.xmm .mm12)) (.avx (.xmm .mm2))),
     .avx .W64 .W256 (.vmovups (.avx (.ymm .mm1)) (.avx (.ymm .mm15))),
     .avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1)) (.avx (.ymm .mm2))),
     .avx .W64 .W256 .vzeroupper].all extXVB = true ∧
    [Instr.avx .W64 .W128 (.vmovdqu (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W256 (.vmovdqu (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.ymm .mm1))),
     .avx .W64 .W256 (.vmovups (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.avx (.ymm .mm1))),
     .avx .W64 .W256 (.vmovups (.avx (.ymm .mm1)) (.mem ⟨some (.reg .rdi), none, .int64 0⟩)),
     .avx .W64 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2)) (.avx (.xmm .mm3))),
     .regular .W64 .W64 (.mulx (.low .rax .W64) (.low .rbx .W64) (.reg (.low .rcx .W64)))].all
      (fun i => !extXVB i) = true := by decide +kernel

theorem vexProg_progIn : ProgIn S_extX vexProg :=
  progIn_of_all (fun _ => extXVB_sound) vexProg_classified

/-- The bytes of each directive of `vexProg` under `Enc.encX` and the default hint. -/
def vexBytes : List (List Nat) :=
  [[0x48, 0x01, 0xD8], [0xC5, 0xFE, 0x6F, 0xCA], [0xC5, 0xF8, 0x77], [0xC3]]

/-- `vexProg` at 0x401000, no GOT. -/
def vexImage : Image := ⟨0x401000, vexProg, vexBytes, []⟩

theorem vex_noWrap : vexImage.NoWrap := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem vexImage_checkX : vexImage.checkX = true := by decide +kernel

/-- The `Host` of `vexProg`. -/
@[instance_reducible] def vexHost : Host := vexImage.host vex_noWrap

section
attribute [local instance] vexHost

theorem vex_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  vexImage.encodableX vex_noWrap vexImage_checkX

theorem vexHost_progIn : ProgIn S_extX Host.prog := vexProg_progIn

private theorem vex_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64))
      (.reg (.low .rbx .W64)))) : Directive) := rfl

private theorem vex_prog_1 :
    Host.prog[1]? = some (.instr (.avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm1))
      (.avx (.ymm .mm2)))) : Directive) := rfl

private theorem vex_prog_2 :
    Host.prog[2]? = some (.instr (.avx .W64 .W128 .vzeroupper) : Directive) := rfl

private theorem vex_next (k : Nat) (hk : k ≤ 2) :
    Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) =
      Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

private theorem vex_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel

/-- The start vector registers: zmm2 = 2^200 + 7, all others 0. -/
def vexZ0 : RegZmms := { zmm2 := (1#512 <<< 200) + 7#512 }

/-- The vector registers after `vmovdqu ymm1, ymm2`. -/
def vexZ1 : RegZmms := vexZ0.set512 .mm1 (((vexZ0.get512 .mm2).take 256).zeroExtend 512)

/-- Kraken's start state: rax = 5, rbx = 2, zmm2 = 2^200 + 7, at directive 0. -/
def startVex : MachineState := ⟨{ regs := sseRegs0, zmms := vexZ0 }, Host.addrOf 0⟩

/-- `R` holds for a start state with no data memory at a directive address. -/
theorem vex_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) (d : MachineData)
    (hd : d.dmem = ∅) (k : Nat) (hk : k ≤ 4) :
    ∃ σ, R Enc.encX (fun _ => hintX0) ⟨d, Host.addrOf k⟩ σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne vex_encodableX
    (vexImage.codeConsistentX vex_noWrap _)
    (fun _ ha => absurd ha (by rw [hd]; exact Std.ExtHashMap.not_mem_empty))
    (vex_canonical k hk) (fun _ _ _ h => absurd h (by rw [hd]; exact Std.ExtHashMap.not_mem_empty))

/-- Kraken: the first step of `startVex` (`add rax, rbx`), shared by both runs below. -/
private theorem vex_step_add :
    step1C startVex (fun s => s.data.regs = sseRegs1 ∧ s.data.zmms = vexZ0 ∧
      s.pc = Host.addrOf 1) := by
  unfold step1C
  rw [step1_eq_instrEffect vex_prog_0 rfl, add_instrEffect]
  refine ⟨⟨rfl, rfl, vex_next 0 (by omega)⟩, ?_, ?_⟩
  · rw [vex_next 0 (by omega)]; exact vex_canonical 1 (by omega)
  · decide +kernel

/-- Kraken: from `startVex`, `add rax, rbx` and `vmovdqu ymm1, ymm2` leave rax = 7 and
zmm1 = 2^200 + 7 (bit 200 copied: the move is 256 bits wide), at directive 2. -/
theorem vex_two_steps :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 7#64 ∧
      s.data.zmms.get512 .mm1 = (1#512 <<< 200) + 7#512 ∧ s.pc = Host.addrOf 2) startVex := by
  refine .step _ _ vex_step_add fun s ⟨hr1, hz1, hp1⟩ => ?_
  refine .step _ (fun s => s.data.regs.get64 .rax = 7#64 ∧
    s.data.zmms.get512 .mm1 = (1#512 <<< 200) + 7#512 ∧ s.pc = Host.addrOf 2) ?_
    fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect vex_prog_1 hp1, Vex.vmovdquY_instrEffect]
  refine ⟨⟨by rw [hr1]; exact (by decide +kernel : sseRegs1.get64 .rax = 7#64),
    by rw [hz1]; exact (by decide +kernel : vexZ1.get512 .mm1 = (1#512 <<< 200) + 7#512),
    vex_next 1 (by omega)⟩, ?_, ?_⟩
  · rw [vex_next 1 (by omega)]; exact vex_canonical 2 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr1]
    exact (by decide +kernel : Canonical (sseRegs1.get64 .rsp))

/-- Kraken: from `startVex`, `add rax, rbx`, `vmovdqu ymm1, ymm2`, `vzeroupper` leave rax = 7 and
zmm1 = 7 (all 512 bits), at directive 3. -/
theorem vex_three_steps :
    Eventually step1C (fun s => s.data.regs.get64 .rax = 7#64 ∧
      s.data.zmms.get512 .mm1 = 7#512 ∧ s.pc = Host.addrOf 3) startVex := by
  refine .step _ _ vex_step_add fun s ⟨hr1, hz1, hp1⟩ => ?_
  refine .step _ (fun s => s.data.regs = sseRegs1 ∧ s.data.zmms = vexZ1 ∧
    s.pc = Host.addrOf 2) ?_ fun s ⟨hr2, hz2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect vex_prog_1 hp1, Vex.vmovdquY_instrEffect]
    refine ⟨⟨hr1, by rw [hz1]; rfl, vex_next 1 (by omega)⟩, ?_, ?_⟩
    · rw [vex_next 1 (by omega)]; exact vex_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]
      exact (by decide +kernel : Canonical (sseRegs1.get64 .rsp))
  refine .step _ (fun s => s.data.regs.get64 .rax = 7#64 ∧
    s.data.zmms.get512 .mm1 = 7#512 ∧ s.pc = Host.addrOf 3) ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect vex_prog_2 hp2, Vex.vzeroupper_effect]
  refine ⟨⟨by rw [hr2]; exact (by decide +kernel : sseRegs1.get64 .rax = 7#64),
    by rw [hz2]; exact (by decide +kernel : vexZ1.zeroUpper.get512 .mm1 = 7#512),
    vex_next 2 (by omega)⟩, ?_, ?_⟩
  · rw [vex_next 2 (by omega)]; exact vex_canonical 3 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr2]
    exact (by decide +kernel : Canonical (sseRegs1.get64 .rsp))

end

/-- `headline_extX` on `vexHost` from `startVex` for a Kraken run whose end states have rax = 7:
the model run has at least one step, since `startVex` has rax = 5 and `R` pins the Kraken state
(`rDetermines`). Shared by the two witnesses below. -/
private theorem vex_witness_of [SailChoice] (hne : Nonempty SailChoice.src.α)
    (post : MachineState → Prop) (hpost : ∀ s, post s → s.data.regs.get64 .rax = 7#64)
    (hev : letI := vexHost; Eventually step1C post startVex) :
    letI := vexHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startVex σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ post s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := vexHost
  obtain ⟨σ, hR⟩ := vex_start_R hne startVex.data rfl 0 (by omega)
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startVex σ _ vexHost_progIn vex_encodableX hR hev
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startVex σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd (hpost _ hp) (by decide +kernel)

/-- `headline_extX` on `vexHost` from `startVex`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 7 and zmm1 = 7, at directive 3. -/
theorem headline_extX_vex_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := vexHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startVex σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 7#64 ∧
        s'.data.zmms.get512 .mm1 = 7#512 ∧ s'.pc = Host.addrOf 3 ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  obtain ⟨σ, hR, n, σ', s', hn, hrun, ⟨hrax, hx, hpc⟩, hR'⟩ :=
    vex_witness_of hne _ (fun _ h => h.1) vex_three_steps
  exact ⟨σ, hR, n, σ', s', hn, hrun, hrax, hx, hpc, hR'⟩

/-- `headline_extX` on `vexHost` from `startVex`, stopped after the ymm move: a model run of at
least one step to a state `R`-related to a Kraken state with zmm1 = 2^200 + 7, at directive 2.
With `headline_extX_vex_witness` it observes both VEX steps: bit 200 set, then cleared. -/
theorem headline_extX_vex_witness_move [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := vexHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startVex σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ s'.data.regs.get64 .rax = 7#64 ∧
        s'.data.zmms.get512 .mm1 = (1#512 <<< 200) + 7#512 ∧ s'.pc = Host.addrOf 2 ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  obtain ⟨σ, hR, n, σ', s', hn, hrun, ⟨hrax, hx, hpc⟩, hR'⟩ :=
    vex_witness_of hne _ (fun _ h => h.1) vex_two_steps
  exact ⟨σ, hR, n, σ', s', hn, hrun, hrax, hx, hpc, hR'⟩

end KrakenRefinement.Ext
