import Kraken.X64.Syntax

/-!
# CPU features an instruction needs beyond baseline x86-64

`featuresNeeded i` lists the CPUID feature flags an instruction `i` needs beyond baseline x86-64.
It is a syntactic function of the operation (and, for vector operations, of the vector width), so
membership is decidable. Nothing in the frozen statements mentions it: the refinement theorems
assume a CPU with every feature the model implements (DESIGN §3.8); the theorems over
`featuresNeeded` (`Features/*.lean`) say which features each proved set actually uses.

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
against the "CPUID Feature Flag" column of each instruction page (TZCNT, LZCNT, POPCNT, MULX,
RORX, SHLX, ADCX, ADOX, PSHUFB, PALIGNR, PBLENDW, SHA256RNDS2/MSG1/MSG2, VPADDD, PSRLD, MOVUPS,
MOVD/MOVQ, VZEROUPPER, VPRORD, VPTERNLOGD, MOVDQA32, MOVDQU32). For the EVEX forms the SDM gives
"(AVX512VL AND AVX512F) OR AVX10.1": the list below names the AVX-512 alternative. The AMD
column was not page-checked.

| feature    | CPUID bit                          | operations here                          |
|------------|------------------------------------|------------------------------------------|
| `ssse3`    | CPUID.01H:ECX.SSSE3[bit 9]         | `pshufb`, `palignr`                      |
| `sse41`    | CPUID.01H:ECX.SSE4_1[bit 19]       | `pblendw`                                |
| `popcnt`   | CPUID.01H:ECX.POPCNT[bit 23]       | `popcnt`                                 |
| `lzcnt`    | CPUID.80000001H:ECX.LZCNT[bit 5]   | `lzcnt` (AMD: ABM)                       |
| `bmi1`     | CPUID.(07H,0):EBX.BMI1[bit 3]      | `tzcnt`                                  |
| `bmi2`     | CPUID.(07H,0):EBX.BMI2[bit 8]      | `mulx`, `rorx`, `shlx`, `shrx`, `sarx`   |
| `adx`      | CPUID.(07H,0):EBX.ADX[bit 19]      | `adcx`, `adox`                           |
| `avx`      | CPUID.01H:ECX.AVX[bit 28]          | VEX moves, VEX.128 `vpaddd`/`vpsrld`, `vmovd`/`vmovq`, `vzeroupper` |
| `avx2`     | CPUID.(07H,0):EBX.AVX2[bit 5]      | VEX.256 `vpaddd`, `vpsrld`               |
| `sha`      | CPUID.(07H,0):EBX.SHA[bit 29]      | `sha256rnds2`, `sha256msg1`, `sha256msg2` |
| `avx512f`  | CPUID.(07H,0):EBX.AVX512F[bit 16]  | EVEX forms                               |
| `avx512vl` | CPUID.(07H,0):EBX.AVX512VL[bit 31] | EVEX forms at 128 and 256 bits           |

`tzcnt` and `lzcnt` are the dangerous ones: on a CPU without BMI1 (LZCNT) the `f3` prefix is
ignored and the bytes execute as `bsf` (`bsr`), which differ on a zero source and in the flags.
An AVX instruction also needs the OS to have enabled the vector state (CPUID.01H:ECX.OSXSAVE and
XCR0); that is a property of the machine state (issue I-131), not of the instruction, and is not
a feature here.

**Which encoding.** A vector operation is listed with the features of the encoding the project's
encoder `Enc.encX` emits for it: legacy SSE for `movups` .. `pblendw` and the SHA operations, VEX
for the `v`-operations at 128 and 256 bits (`vpsrld` at 512 bits and the `…32`, `vprord`,
`vpternlogd` operations are EVEX). An operand among xmm16-31 has only an EVEX encoding (AVX512F,
and AVX512VL below 512 bits) and `Enc.encX` encodes no VEX or legacy instruction with one
(`Enc.vecNum` is `none`), so such an instruction is in no `Encodable` program; its value here is
that of the same operation on xmm0-15. Likewise an operation at a width it does not exist at
(`movups` on ymm, `mulx` at 8 bits) has no encoding and gets the value of the operation.
-/

namespace KrakenRefinement.Features

/-- CPUID feature flags beyond baseline x86-64 (x86-64-v1). -/
inductive Feature
  | ssse3 | sse41 | popcnt | lzcnt | bmi1 | bmi2 | adx | avx | avx2 | sha | avx512f | avx512vl
  deriving DecidableEq, Repr

/-- Features of a scalar operation: they depend on the operation only. -/
def opFeatures {w : Width} : Operation w → List Feature
  | .tzcnt .. => [.bmi1]
  | .lzcnt .. => [.lzcnt]
  | .popcnt .. => [.popcnt]
  | .mulx .. | .rorx .. | .shlx .. | .shrx .. | .sarx .. => [.bmi2]
  | .adcx .. | .adox .. => [.adx]
  | _ => []

/-- A `v`-operation VEX-encoded at 128 and 256 bits: AVX at 128, `f256` at 256, and the EVEX
form (AVX512F) at 512. -/
def vexFeatures (f256 : Feature) : AvxWidth → List Feature
  | .W128 => [.avx]
  | .W256 => [f256]
  | .W512 => [.avx512f]

/-- An EVEX-only operation: AVX512F, and AVX512VL below 512 bits. -/
def evexFeatures : AvxWidth → List Feature
  | .W512 => [.avx512f]
  | _ => [.avx512f, .avx512vl]

/-- Features of a vector operation of width `w`. -/
def avxOpFeatures {w : AvxWidth} : AvxOperation w → List Feature
  -- SSE and SSE2 (baseline)
  | .movups .. | .movaps .. | .subps .. | .addps .. => []
  | .movdqu .. | .movdqa .. | .paddd .. | .pshufd .. => []
  | .pshufb .. | .palignr .. => [.ssse3]
  | .pblendw .. => [.sse41]
  | .vmovups .. | .vmovaps .. | .vmovdqa .. | .vmovdqu .. => vexFeatures .avx w
  | .vpaddd .. | .vpsrld .. => vexFeatures .avx2 w
  | .vmovIn .. | .vmovOut .. | .vmovq .. | .vzeroupper => [.avx]
  | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 .. => [.sha]
  | .vmovdqu32 .. | .vmovdqa32 .. | .vprord .. | .vpternlogd .. => evexFeatures w

/-- The CPUID features instruction `i` needs beyond baseline x86-64. -/
def featuresNeeded : Instr → List Feature
  | .regular _ _ op => opFeatures op
  | .avx _ _ op => avxOpFeatures op

/-- `featuresNeeded i ⊆ F` from a Boolean check, for closing goals by computation. -/
theorem subset_of_all {l F : List Feature} (h : l.all (fun f => decide (f ∈ F)) = true) :
    l ⊆ F := by
  intro f hf
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

end KrakenRefinement.Features
