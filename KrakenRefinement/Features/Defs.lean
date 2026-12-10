import Kraken.X64.Syntax

/-!
# CPU features an instruction needs beyond baseline x86-64

`featuresNeeded i` lists the CPUID feature flags an instruction `i` needs beyond baseline x86-64.
It is a syntactic function of the operation and, for vector operations, of the vector width and of
whether a VEX-form operation has a register among 16-31 (`usesHighVex`), so membership is
decidable.
Nothing in the frozen statements mentions it: the refinement theorems assume a CPU with every
feature the model implements (DESIGN §3.8); the theorems over `featuresNeeded`
(`Features/*.lean`) say which features each proved set actually uses.

**Baseline.** x86-64 baseline is the psABI's x86-64-v1 level: among other things CMOV
(CPUID.01H:EDX[15]), SSE (EDX[25]) and SSE2 (EDX[26]), which every x86-64 CPU has. An instruction
that needs only these needs no feature here. The multi-byte `nop` (`0f 1f /0`) and the bit
instructions (`bt`, `bts`, `btc`, `bsr`, `bswap`, `shld`, `shrd`) are baseline too.

**Sources.** Each feature cites the CPUID bit that the Intel SDM Vol. 2 instruction page names in
its "CPUID Feature Flag" column (or the operation description) and that AMD's APM Vol. 3,
Appendix D ("Instruction Subsets and CPUID Feature Flags") lists for the same instruction.
The bits and the per-instruction flags below were checked against the Intel SDM, order number
325462-093US (September 2026): the bits against Vol. 2A "CPUID—CPU Identification" (leaf 01H ECX
and EDX, leaf 07H.00H EBX, leaf 80000001H ECX, PDF pages 450-451, 466-467 and 528), and the flags
against the "CPUID Feature Flag" column of each instruction page (TZCNT, LZCNT, MULX, RORX,
SHLX, SHRX, SARX, ADCX, ADOX, PSHUFB, PALIGNR, PBLENDW, SHA256RNDS2/MSG1/MSG2, VPADDD, PSRLD,
MOVUPS, MOVAPS, MOVDQA, MOVDQU, MOVD/MOVQ, VZEROUPPER, VPRORD, VPTERNLOGD, MOVDQA32, MOVDQU32,
VEX and EVEX rows). The POPCNT page has no flag column: its bit is the one its #UD condition
names, CPUID.01H:ECX.POPCNT[23], which is the leaf 01H entry. For the EVEX forms the SDM gives
"(AVX512VL AND AVX512F) OR AVX10.1" (EVEX VMOVD/VMOVQ: "AVX512F OR AVX10.1"): the list below
names the AVX-512 alternative. The AMD column was not page-checked.

| feature    | CPUID bit                          | operations here                          |
|------------|------------------------------------|------------------------------------------|
| `ssse3`    | CPUID.01H:ECX.SSSE3[bit 9]         | `pshufb`, `palignr`                      |
| `sse41`    | CPUID.01H:ECX.SSE4_1[bit 19]       | `pblendw`                                |
| `popcnt`   | CPUID.01H:ECX.POPCNT[bit 23]       | `popcnt`                                 |
| `lzcnt`    | CPUID.80000001H:ECX.LZCNT[bit 5]   | `lzcnt` (AMD: ABM)                       |
| `bmi1`     | CPUID.(07H,0):EBX.BMI1[bit 3]      | `tzcnt`                                  |
| `bmi2`     | CPUID.(07H,0):EBX.BMI2[bit 8]      | `mulx`, `rorx`, `shlx`, `shrx`, `sarx`   |
| `adx`      | CPUID.(07H,0):EBX.ADX[bit 19]      | `adcx`, `adox`                           |
| `avx`      | CPUID.01H:ECX.AVX[bit 28]          | VEX forms with registers 0-15            |
| `avx2`     | CPUID.(07H,0):EBX.AVX2[bit 5]      | VEX.256 `vpaddd`, `vpsrld` (register)    |
| `sha`      | CPUID.(07H,0):EBX.SHA[bit 29]      | `sha256rnds2`, `sha256msg1`, `sha256msg2` |
| `avx512f`  | CPUID.(07H,0):EBX.AVX512F[bit 16]  | EVEX forms                               |
| `avx512vl` | CPUID.(07H,0):EBX.AVX512VL[bit 31] | EVEX forms at 128 and 256 bits           |

`tzcnt` and `lzcnt` are the dangerous ones: on a CPU without BMI1 (LZCNT) the `f3` prefix is
ignored and the bytes execute as `bsf` (`bsr`), which differ on a zero source and in the flags.
An AVX instruction also needs the OS to have enabled the vector state (CPUID.01H:ECX.OSXSAVE and
XCR0); that is a property of the machine state, not of the instruction, and is not a feature
here. The pinned state enables it (CR4.OSXSAVE = 1, XCR0 = `0x2E7`; DESIGN §3.3, issue I-131
closed by round 4 stage S).

**Registers 16-31.** xmm/ymm/zmm16-31 are reachable only through an EVEX prefix. With registers
0-15 a vector operation gets the features of its legacy or VEX encoding: legacy SSE for `movups`
.. `pblendw` and the SHA operations, VEX for the `v`-operations at 128 and 256 bits. `vpsrld` at
512 bits or with a memory source (`EVEX.66.0f.W0 72 /2 ib`; the VEX form takes a register source)
and the `…32`, `vprord`, `vpternlogd` operations exist only as EVEX and get its features whatever
their registers. The features depend on the registers only for a VEX-form operation (`vmovups`,
`vmovaps`, `vmovdqa`, `vmovdqu`, `vpaddd`, `vpsrld` at 128 or 256 bits, `vmovd`/`vmovq`) with a
register among 16-31 (`usesHighVex`): it gets what GNU as 2.42 assembles Kraken's text into
(checked: `test/features/as-high.out`, made by
`test/features/as-high.sh`), EVEX, AVX512F and, below 512 bits, AVX512VL (`vmovd`,
`vmovq`: AVX512F). GNU as rejects `vmovdqa`/`vmovdqu` with such a register ("no EVEX encoding");
they keep the value of the EVEX form. Legacy SSE operations and the SHA operations have no
encoding with such a register and keep the value of the operation (GNU as rejects the SSE ones;
GNU as 2.42 emits an EVEX map-4 form for SHA, `62 e4 7c 08 dc c1` for `sha256msg1 xmm16, xmm1`,
but that promotion was removed from the APX specification and from GNU as 2.43, so no CPU is known
to run it), so `usesHighVex` is false for them. `Enc.encX` encodes no instruction with
`usesHighVex i = true` (`usesHighVex_of_encodable`, `Features/Enc.lean`), so the `_low` bounds
(hypothesis `usesHighVex i = false`) apply to every instruction of an `Encodable` program. An
operation at a width it does not exist at (`movups` on ymm, `mulx` at 8 bits) has no encoding and
gets the value of the operation.
-/

namespace KrakenRefinement.Features

/-- CPUID feature flags beyond baseline x86-64 (x86-64-v1). -/
inductive Feature
  | ssse3 | sse41 | popcnt | lzcnt | bmi1 | bmi2 | adx | avx | avx2 | sha | avx512f | avx512vl
  deriving DecidableEq, Repr

/-- Features of a scalar operation: they depend on the operation only. Every constructor is listed,
so a constructor added to Kraken's `Operation` fails to compile here until it is classified. -/
def opFeatures {w : Width} : Operation w → List Feature
  | .tzcnt .. => [.bmi1]
  | .lzcnt .. => [.lzcnt]
  | .popcnt .. => [.popcnt]
  | .mulx .. | .rorx .. | .shlx .. | .shrx .. | .sarx .. => [.bmi2]
  | .adcx .. | .adox .. => [.adx]
  | .mov .. | .movsx .. | .movzx .. | .push .. | .pop .. | .setcc .. | .cmovcc .. => []
  | .movs .. | .stos .. | .lea .. => []
  | .add .. | .adc .. | .inc .. | .dec .. | .neg .. | .sub .. | .sbb .. | .cmp .. => []
  | .mul .. | .imul1 .. | .imul .. => []
  | .test .. | .and .. | .not .. | .or .. | .xor .. => []
  | .shl .. | .shr .. | .sar .. | .shld .. | .shrd .. | .rol .. | .ror .. | .rcl .. | .rcr .. => []
  | .bswap .. | .bsr .. | .btc .. | .xchg .. | .bt .. | .bts .. => []
  | .cld | .std | .jcc .. | .jmp .. | .call .. | .ret | .nop .. | .nopalign .. => []

/-- Whether a vector register is one of xmm/ymm/zmm16-31 (reachable only through EVEX). -/
def RegMm.isHigh : RegMm → Bool
  | .mm16 | .mm17 | .mm18 | .mm19 | .mm20 | .mm21 | .mm22 | .mm23 => true
  | .mm24 | .mm25 | .mm26 | .mm27 | .mm28 | .mm29 | .mm30 | .mm31 => true
  | _ => false

/-- Whether a vector register operand is one of xmm/ymm/zmm16-31. -/
def avxRegHigh {w : AvxWidth} : AvxReg w → Bool
  | .xmm r | .ymm r | .zmm r => RegMm.isHigh r

/-- Whether a vector register-or-memory operand is a register among 16-31. -/
def avxRmHigh {w : AvxWidth} : AvxRegOrMem w → Bool
  | .avx r => avxRegHigh r
  | .mem _ => false

/-- Whether a width is one a VEX encoding reaches (128 or 256 bits). -/
def vexWidth : AvxWidth → Bool
  | .W512 => false
  | _ => true

/-- Whether a vector operation is a VEX-form operation with a register operand among 16-31, which
only EVEX reaches: the moves, `vpaddd` and register-source `vpsrld` at 128/256 bits, and
`vmovd`/`vmovq` at any width (as `avxOpFeatures` reads `high`). Exactly then its features depend on
the register numbers. -/
def avxOpHighVex {w : AvxWidth} : AvxOperation w → Bool
  | .vmovups d s | .vmovaps d s | .vmovdqa d s | .vmovdqu d s =>
    vexWidth w && (avxRmHigh d || avxRmHigh s)
  | .vpsrld d (.avx s) _ => vexWidth w && (avxRmHigh d || avxRegHigh s)
  | .vpaddd d s₁ s₂ => vexWidth w && (avxRmHigh d || avxRmHigh s₁ || avxRmHigh s₂)
  | .vmovIn _ r _ | .vmovOut _ _ r => avxRegHigh r
  | .vmovq a b => avxRegHigh a || avxRegHigh b
  -- no VEX form at all (legacy SSE, SHA) or EVEX-only: the features do not depend on registers
  | .vpsrld _ (.mem _) _ => false
  | .movups .. | .movaps .. | .subps .. | .addps .. => false
  | .movdqu .. | .movdqa .. | .paddd .. | .pshufd .. => false
  | .pshufb .. | .palignr .. | .pblendw .. => false
  | .vzeroupper => false
  | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 .. => false
  | .vmovdqu32 .. | .vmovdqa32 .. | .vprord .. | .vpternlogd .. => false

/-- Whether instruction `i` is a VEX-form vector operation with a register among
xmm/ymm/zmm16-31 (so it needs an EVEX encoding instead). -/
def usesHighVex : Instr → Bool
  | .regular .. => false
  | .avx _ _ op => avxOpHighVex op

/-- A `v`-operation that has a VEX form at 128 and 256 bits: with registers 0-15, AVX at 128 and
`f256` at 256; with a register among 16-31 (`high`), the EVEX form, AVX512F and AVX512VL; at 512
bits always the EVEX form, AVX512F. -/
def vexFeatures (high : Bool) (f256 : Feature) : AvxWidth → List Feature
  | .W128 => bif high then [.avx512f, .avx512vl] else [.avx]
  | .W256 => bif high then [.avx512f, .avx512vl] else [f256]
  | .W512 => [.avx512f]

/-- An EVEX-only operation: AVX512F, and AVX512VL below 512 bits. -/
def evexFeatures : AvxWidth → List Feature
  | .W512 => [.avx512f]
  | _ => [.avx512f, .avx512vl]

/-- Features of a vector operation of width `w`, given whether it is a VEX-form operation with a
register among 16-31 (`high`, as `avxOpHighVex`). -/
def avxOpFeatures (high : Bool) {w : AvxWidth} : AvxOperation w → List Feature
  -- SSE and SSE2 (baseline); with a register among 16-31 GNU as rejects them
  | .movups .. | .movaps .. | .subps .. | .addps .. => []
  | .movdqu .. | .movdqa .. | .paddd .. | .pshufd .. => []
  | .pshufb .. | .palignr .. => [.ssse3]
  | .pblendw .. => [.sse41]
  | .vmovups .. | .vmovaps .. | .vmovdqa .. | .vmovdqu .. => vexFeatures high .avx w
  -- `vpsrld` with a memory source exists only as EVEX (`EVEX.66.0f.W0 72 /2 ib`)
  | .vpsrld _ (.mem _) _ => evexFeatures w
  | .vpaddd .. | .vpsrld .. => vexFeatures high .avx2 w
  | .vmovIn .. | .vmovOut .. | .vmovq .. => bif high then [.avx512f] else [.avx]
  | .vzeroupper => [.avx]
  | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 .. => [.sha]
  | .vmovdqu32 .. | .vmovdqa32 .. | .vprord .. | .vpternlogd .. => evexFeatures w

/-- The features of `i` when `high` says whether it is a VEX-form operation with a register among
16-31 (`usesHighVex`). -/
def featuresAt (high : Bool) : Instr → List Feature
  | .regular _ _ op => opFeatures op
  | .avx _ _ op => avxOpFeatures high op

/-- The CPUID features instruction `i` needs beyond baseline x86-64. -/
def featuresNeeded (i : Instr) : List Feature := featuresAt (usesHighVex i) i

/-- `featuresNeeded i ⊆ F` from a Boolean check, for closing goals by computation. -/
theorem subset_of_all {l F : List Feature} (h : l.all (fun f => decide (f ∈ F)) = true) :
    l ⊆ F := by
  intro f hf
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

/-- A bound on `featuresNeeded` over `P` from a bound on `featuresAt` for both values of `high`. -/
theorem features_of_at {P : Instr → Prop} {F : List Feature}
    (h : ∀ high i, P i → featuresAt high i ⊆ F) : ∀ i, P i → featuresNeeded i ⊆ F :=
  fun i hi => h _ i hi

/-- A bound on `featuresNeeded` over the members of `P` that are not a VEX-form operation with a
register among 16-31 (`usesHighVex i = false`). -/
theorem features_low_of_at {P : Instr → Prop} {F : List Feature}
    (h : ∀ i, P i → featuresAt false i ⊆ F) :
    ∀ i, P i → usesHighVex i = false → featuresNeeded i ⊆ F := by
  intro i hi hl
  unfold featuresNeeded
  rw [hl]
  exact h i hi

end KrakenRefinement.Features
