import KrakenRefinement.Ext.SseMemWitness

/-!
# Stage E14: non-vacuity of `headline_extX` through `paddd` and `pshufd` (EXTEND-ABC §2.3 (5))

`arithHost` lays out `arithProg` at 0x401000 with the bytes `Enc.encX` emits under the default
hint (`arithImage_checkX`, by kernel evaluation):

```
0x401000  48 01 d8         add rax, rbx
0x401003  66 0f fe ca      paddd xmm1, xmm2
0x401007  66 0f 70 d9 1b   pshufd xmm3, xmm1, 0x1b
0x40100c  c3               ret
```

Every premise of `headline_extX` holds on it: `ProgIn S_extX` (`arithProg_progIn`, from the
classifier `extXVB`), `Encodable Enc.encX` (`arith_encodableX`), `R` for the start state
(`sse_start_R`-style, by `rTotal`), and a Kraken run whose steps are not `False`:
`arith_three_steps`, from `startArith` (rax = 5, rbx = 2, zmm1 = 2^300 + the dwords
`4 3 2 0xffffffff`, zmm2 = the dwords `0x10 0x20 0x30 2`), runs `add`, `paddd` and `pshufd`
and reaches rax = 7, zmm1 = 2^300 + the dwords `0x14 0x23 0x32 1` (lane 0 wraps; bits 128-511
kept) and xmm3 = the dwords of xmm1 reversed (`0x1b` selects 3 2 1 0), at directive 3.
`headline_extX_arith_witness` applies `headline_extX` to it.

`arithCases` checks by `decide +kernel` that the classifier accepts `paddd` and `pshufd` between
registers (registers above 7, address size 32, a label-free non-literal immediate) and from
base-register memory operands (index, scale, negative and 32-bit displacements, `rsp`/`rbp`/`r13`
bases), and rejects rip-relative, base-less and address-size-32 memory sources and a ymm `paddd`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify

namespace KrakenRefinement.Ext

/-- A scalar `add`, `paddd xmm1, xmm2`, `pshufd xmm3, xmm1, 0x1b` and `ret`. -/
def arithProg : Program :=
  [.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.reg (.low .rbx .W64)))),
   .instr (.avx .W64 .W128 (.paddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2)))),
   .instr (.avx .W64 .W128 (.pshufd (.avx (.xmm .mm3)) (.avx (.xmm .mm1)) (.int64 0x1b))),
   .instr (.regular .W64 .W64 .ret)]

theorem arithProg_classified : allInstrs extXVB arithProg = true := by decide +kernel

/-- The classifier accepts `paddd` and `pshufd` between xmm registers and from base-register
memory operands, and rejects the neighbouring forms outside `S_extX`. -/
theorem arithCases :
    [Instr.avx .W64 .W128 (.paddd (.avx (.xmm .mm9)) (.avx (.xmm .mm15))),
     .avx .W32 .W128 (.paddd (.avx (.xmm .mm0)) (.avx (.xmm .mm0))),
     .avx .W64 .W128 (.pshufd (.avx (.xmm .mm8)) (.avx (.xmm .mm2)) (.int64 0xff)),
     .avx .W64 .W128 (.pshufd (.avx (.xmm .mm1)) (.avx (.xmm .mm12))
       (.sub (.int64 0x100) (.int64 1))),
     .avx .W64 .W128 (.paddd (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .avx .W64 .W128 (.paddd (.avx (.xmm .mm11)) (.mem ⟨some (.reg .r13), some ⟨.r9, .W64⟩,
       .int64 (-0x80)⟩)),
     .avx .W64 .W128 (.pshufd (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsp), none, .int64 0x10⟩)
       (.int64 0x1b)),
     .avx .W64 .W128 (.pshufd (.avx (.xmm .mm14)) (.mem ⟨some (.reg .rbp), some ⟨.rcx, .W8⟩,
       .int64 0x1000⟩) (.int64 0xe4))].all extXVB = true ∧
    [Instr.avx .W64 .W128 (.paddd (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .int64 0⟩)),
     .avx .W64 .W128 (.pshufd (.avx (.xmm .mm1)) (.mem ⟨some .rip, none, .int64 0⟩)
       (.int64 0)),
     .avx .W32 .W128 (.paddd (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .avx .W64 .W128 (.pshufd (.avx (.xmm .mm1)) (.mem ⟨none, some ⟨.rcx, .W16⟩, .int64 0⟩)
       (.int64 0)),
     .avx .W64 .W256 (.paddd (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))].all
      (fun i => !extXVB i) = true := by decide +kernel

theorem arithProg_progIn : ProgIn S_extX arithProg :=
  progIn_of_all (fun _ => extXVB_sound) arithProg_classified

/-- The bytes of each directive of `arithProg` under `Enc.encX` and the default hint. -/
def arithBytes : List (List Nat) :=
  [[0x48, 0x01, 0xD8], [0x66, 0x0F, 0xFE, 0xCA], [0x66, 0x0F, 0x70, 0xD9, 0x1B], [0xC3]]

/-- `arithProg` at 0x401000, no GOT. -/
def arithImage : Image := ⟨0x401000, arithProg, arithBytes, []⟩

theorem arith_noWrap : arithImage.NoWrap := by decide +kernel

/-- Every instruction encodes under `Enc.encX`, at its address, to exactly its bytes above. -/
theorem arithImage_checkX : arithImage.checkX = true := by decide +kernel

/-- The `Host` of `arithProg`. -/
@[instance_reducible] def arithHost : Host := arithImage.host arith_noWrap

/-- The start vector registers: zmm1 = 2^300 + the dwords `4 3 2 0xffffffff`, zmm2 = the dwords
`0x10 0x20 0x30 2`. -/
def arithZ0 : RegZmms :=
  { zmm1 := (1#512 <<< 300) + 0x00000004_00000003_00000002_ffffffff#512,
    zmm2 := 0x00000010_00000020_00000030_00000002#512 }

/-- The low 128 bits of `paddd xmm1, xmm2` on `arithZ0`: lane-wise sums modulo 2^32. -/
def arithSum : BitVec 128 := 0x00000014_00000023_00000032_00000001#128

/-- `pshufd` with `0x1b` on `arithSum`: the dwords reversed. -/
def arithShuf : BitVec 128 := 0x00000001_00000032_00000023_00000014#128

theorem arithSum_eq : BitVec.packedBinOp 32 (· + ·) ((arithZ0.get512 .mm1).take 128)
    ((arithZ0.get512 .mm2).take 128) = arithSum := by
  apply BitVec.eq_of_toNat_eq
  rw [Model.Simd.packedAdd_toNat 4 128 rfl]
  decide +kernel

/-- The vector registers after `paddd xmm1, xmm2`. -/
def arithZ1 : RegZmms := arithZ0.set512 .mm1 ((arithZ0.get512 .mm1).replaceLow arithSum)

theorem arithShuf_eq :
    ((arithZ1.get512 .mm1).take 128).shuffleDwords ((0x1b : Int64).toBitVec.take 8) =
      arithShuf := by decide +kernel

section
attribute [local instance] arithHost

theorem arith_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  arithImage.encodableX arith_noWrap arithImage_checkX

theorem arithHost_progIn : ProgIn S_extX Host.prog := arithProg_progIn

private theorem arith_prog_0 :
    Host.prog[0]? = some (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64))
      (.reg (.low .rbx .W64)))) : Directive) := rfl

private theorem arith_prog_1 :
    Host.prog[1]? = some (.instr (.avx .W64 .W128 (.paddd (.avx (.xmm .mm1))
      (.avx (.xmm .mm2)))) : Directive) := rfl

private theorem arith_prog_2 :
    Host.prog[2]? = some (.instr (.avx .W64 .W128 (.pshufd (.avx (.xmm .mm3))
      (.avx (.xmm .mm1)) (.int64 0x1b))) : Directive) := rfl

private theorem arith_next (k : Nat) (hk : k ≤ 2) :
    Host.addrOf k + Int64.ofNat (Kraken.Layout.instrSize Instr ConstExpr k) =
      Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

private theorem arith_canonical (k : Nat) (hk : k ≤ 4) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel

/-- Kraken's start state: rax = 5, rbx = 2, `arithZ0`, at directive 0. -/
def startArith : MachineState := ⟨{ regs := sseRegs0, zmms := arithZ0 }, Host.addrOf 0⟩

theorem arith_start_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startArith σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne arith_encodableX
    (arithImage.codeConsistentX arith_noWrap _)
    (fun _ ha => absurd ha Std.ExtHashMap.not_mem_empty)
    (arith_canonical 0 (by omega)) (fun _ _ _ h => absurd h Std.ExtHashMap.not_mem_empty)

/-- The post of the run. -/
def arithPost (s : MachineState) : Prop :=
  s.data.regs.get64 .rax = 7#64 ∧
    s.data.zmms.get512 .mm1 = (1#512 <<< 300) + arithSum.setWidth 512 ∧
    (s.data.zmms.get512 .mm3).take 128 = arithShuf ∧ s.pc = Host.addrOf 3

/-- Kraken: from `startArith`, `add rax, rbx`, `paddd xmm1, xmm2` and `pshufd xmm3, xmm1, 0x1b`
reach `arithPost`. -/
theorem arith_three_steps : Eventually step1C arithPost startArith := by
  refine .step _ (fun s => s.data.regs = sseRegs1 ∧ s.data.zmms = arithZ0 ∧
    s.pc = Host.addrOf 1) ?_ fun s ⟨hr1, hz1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect arith_prog_0 rfl, add_instrEffect]
    refine ⟨⟨rfl, rfl, arith_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [arith_next 0 (by omega)]; exact arith_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (fun s => s.data.regs = sseRegs1 ∧ s.data.zmms = arithZ1 ∧
    s.pc = Host.addrOf 2) ?_ fun s ⟨hr2, hz2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect arith_prog_1 hp1, Sse.paddd_instrEffect]
    refine ⟨⟨hr1, by rw [hz1, arithSum_eq]; rfl, arith_next 1 (by omega)⟩, ?_, ?_⟩
    · rw [arith_next 1 (by omega)]; exact arith_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]
      exact (by decide +kernel : Canonical (sseRegs1.get64 .rsp))
  refine .step _ arithPost ?_ fun s h => .done _ h
  unfold step1C
  have hsh : ((arithZ1.get512 .mm1).take 128).shuffleDwords (Sse.immByte 2 (.int64 0x1b)) =
      arithShuf := arithShuf_eq
  rw [step1_eq_instrEffect arith_prog_2 hp2, Sse.pshufd_instrEffect, hz2, hsh]
  refine ⟨⟨by rw [hr2]; exact (by decide +kernel : sseRegs1.get64 .rax = 7#64),
    (by decide +kernel : (arithZ1.set512 .mm3 ((arithZ1.get512 .mm3).replaceLow
      arithShuf)).get512 .mm1 = (1#512 <<< 300) + arithSum.setWidth 512),
    (by decide +kernel : ((arithZ1.set512 .mm3 ((arithZ1.get512 .mm3).replaceLow
      arithShuf)).get512 .mm3).take 128 = arithShuf),
    arith_next 2 (by omega)⟩, ?_, ?_⟩
  · rw [arith_next 2 (by omega)]; exact arith_canonical 3 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr2]
    exact (by decide +kernel : Canonical (sseRegs1.get64 .rsp))

end

/-- `headline_extX` on `arithHost` from `startArith`: a model run of at least one step to a state
`R`-related to a Kraken state with rax = 7, xmm1 = the lane-wise sum (bits 128-511 kept) and
xmm3 = its dwords reversed, at directive 3. -/
theorem headline_extX_arith_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := arithHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startArith σ ∧
      ∃ n σ' s', 0 < n ∧ runN n σ = some σ' ∧ arithPost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := arithHost
  obtain ⟨σ, hR⟩ := arith_start_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extX (hints := fun _ => hintX0) startArith σ _ arithHost_progIn arith_encodableX hR
      arith_three_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startArith σ hR' hR fun a => (hd a).symm
  subst this
  have h1 : sseRegs0.get64 .rax = 7#64 := hp.1
  exact absurd h1 (by decide +kernel)

end KrakenRefinement.Ext
