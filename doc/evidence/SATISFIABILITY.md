# SATISFIABILITY: is R satisfiable for real programs? (concrete, executable evidence)

Harness: /home/devops/riscv-fuzz/kraken-refinement/satisfiability/ (see its README.md for how to rerun).
Saved results: satisfiability/results/{summary.json, run.log, postcheck.json, fault-injection-swap.trace.jsonl}.
Full run artefacts (traces, encodings and states): sat-work/out/ under the run directory. Nothing was committed.

## Setup (what was actually run)
- Kraken: a copy of upstream 566929d1 at sat-work/kraken, built with `lake build Kraken` on
  nightly-2026-09-21. I installed that toolchain with elan, because it was missing.
- x86isa: a copy of sail-x86-from-acl2/lean at sat-work/x86lean, reusing its built .lake (v4.29.0). Nothing was rebuilt.
- The two drivers exchange states as JSON lines through run.py:
  - KDriver.lean: `lake env lean --run`;
  - XDriver.lean: `lake env lean` + `#eval`, because `Out` already declares `main`, and stdin/stdout are opened as /dev/stdin and /dev/stdout.
- Encoding:
  - Kraken's own printer (`Kraken.X64.ATT.directive`) writes the program, with a marker label `__k_i:` before each directive.
  - GNU as 64-bit assembles it, and nm on the markers gives each directive's size.
  - Kraken `Layout`: start 0x401000, instrSize i = the assembled size. Data-directive sizes are cross-checked against Kraken's `Layout.size`.
  - There are no relocations; this is asserted.
- σ construction (the witness):
  - Smoke.lean's app-view, 64-bit setup: sail_model_init, app_view, ms/fault/peripherals/handle_exceptions/inhibit cleared, initialise_64_bit_mode, CR4 |= 0x600;
  - then s's GPRs, all 32 zmms, flags and DF into rflags (plus bit 1), and rip = pc;
  - the instruction bytes and data-directive bytes at the layout addresses (memKey a = a mod 2^48, from rvm08/wvm08);
  - finally every dmem byte.
- Kraken start state, shared by all programs:
  - GPRs are distinct 64-bit patterns;
  - zmm0, zmm1, zmm15 and zmm31 are non-zero;
  - flags are cf=1 pf=0 af=1 zf=0 sf=1 of=0, and df=0;
  - the stack is 1088 bytes below and 64 bytes above rsp0 = 0x7ffecafee1f8, which is canonical and ≡ 8 mod 16;
  - [rsp0] holds the return address 0x400800, which is canonical and outside the code;
  - heap buffers are at 0x7ffe00001000.
- The checker `checkR` in XDriver.lean is decidable and names every violated clause.
  - It checks RegsAgree (16 GPRs, 32×512-bit zmm), FlagsAgree (bits 0,2,4,6,7,11, DF = bit 10) and PcAgree (rip = pc, pc canonical).
  - MemAgree is checked pointwise. Every dmem byte must be present at memKey with an equal value and a canonical address. Every instruction byte must be present, equal, ∉ dom dmem and canonical. Data directives are unconstrained.
  - UserMode64 covers app_view, ms, fault, handle_exceptions, enable_peripherals, inhibit, n64_bit_modep, CR4&0x600, rflags bit1=1, TF=0 and AC=0.
- Negative controls: for each program at INIT, 27 single mutations of σ or s were applied, one at a time, each to one field:
  - each GPR/zmm/flag/df/rip field;
  - a dmem byte changed or missing;
  - a code byte changed, or a code byte placed in dmem;
  - a non-canonical pc or dmem address;
  - each UserMode64 field.
  `checkR` reported every one under the expected clause: 27/27 for all 22 programs.
- Step loop:
  - Kraken runs one `Executable.step` under three `undefined` oracles (all 0, all 1, mixed). The fields that differ between them form the wildcard mask.
  - x86isa runs x86_fetch_decode_execute (at least once, up to 100000 times) until RIP = the Kraken pc. It requires .ok and ms_reg/fault_reg false after every step.
  - R is checked with the mask. Kraken then continues from its state with the masked fields set to x86isa's values. This is allowed because `undefined` is ∀ in `Effects.All`, so x86isa's value is one Kraken must cover.
  - The loop stops when the Kraken pc has no directive of positive size (it returned to ra, or ran off the end of the program).
  - R is therefore checked at every Kraken step boundary, including the final state.
- Postconditions: postcheck.py checks each final related state against the program's intended result, computed independently in Python. For keccak_f this is a reference Keccak-f[1600], plus callee-saved registers and the return.

## Per-program results (all: R(s0,σ0) holds, 27/27 negative controls, 0 mismatches, 0 x86 errors, postcondition holds)
| program | source | Kraken steps | x86 steps | wildcards (Kraken `undefined`) | notes |
|---|---|---|---|---|---|
| memcpy (n=13) | Examples/Memcpy.lean (import) | 82 | 82 | none | byte loop, SysV `ret` to ra |
| memcpy_n0 (n=0) | same | 4 | 4 | none | |
| swap | Examples.lean (verbatim copy) | 3 | 3 | af (xor) | |
| p2 | Examples.lean | 4 | 4 | af | |
| p2_jump | Examples.lean | 6 | 6 | none | backward jcc |
| p3 (rbx=3) | Examples.lean | 19 | 19 | none | MULX (BMI2) is in x86isa's slice; rdx=256 |
| p5 | Examples.lean | 3 | 3 | none | |
| p6 | Examples.lean | 3 | 3 | none | push/pop |
| p7 | Examples.lean | 4 | 4 | none | `.nops 5/3`; rip-relative load of a `.long end-start` data word placed in the code region |
| move_2_regs_to_heap | Examples.lean | 4 | 4 | none | |
| sib_example (r15=3) | Examples.lean | 4 | 4 | none | SIB addressing |
| alu_mem_example | Examples.lean | 4 | 4 | none | ALU with a memory source |
| dynamic_stack_example | Examples.lean (its proof is `sorry`) | 9 | 9 | none | lea with an index, rsp moved by 1024 |
| sysv_inc (entry sysv_caller) | CallConv/SysVInc.lean | 7 | 7 | none | call/ret, nested |
| win64_inc (entry win64_caller) | CallConv/Win64Inc.lean | 8 | 8 | none | shadow space |
| win64_spill | CallConv/Win64Spill.lean | 5 | 5 | none | movaps store/load (alignment holds with rsp0 ≡ 8 mod 16) |
| flags_mix | mine (KDriver.lean) | 27 | 32 | af/of (shl), af (shr, sar cl), of (rol 7), af/pf/zf/sf (imul, mul), af (and/or/xor/test) | adc/sbb/setc/cmovz/neg/inc/dec/bswap/push/pop/lea/`rep movsb` |
| corpus_memcpy (unaligned, n=21) | leanVM rustc corpus, signatures-faithful.s `memcpy` | 117 | 117 | af (or, test, xor) | |
| corpus_memcpy_aligned (n=24) | same | 26 | 26 | af | 8-byte path |
| corpus_memset (unaligned, n=19) | same, `memset` | 86 | 86 | af | |
| corpus_memset_aligned (n=32) | same | 28 | 28 | af; af/pf/zf/sf (imul) | movabs + imul splat |
| corpus_keccak_f | same, `keccak256::keccak_f` (614 lines, 24 rounds) | 6004 | 6004 | af (xor/and/not, 173 instructions), of (rol, 45 instructions) | reads 192 bytes of round constants from rodata via `leaq anon_0(%rip)`; uses the red zone below rsp |

Total: 22 programs, 6,473 Kraken steps compared, 6,478 x86isa steps, 0 mismatches.

x86isa resolved every Kraken wildcard to 0/false (trivialChoiceSource).

Step counts differ only for `rep movsb` with rcx=5: x86isa takes 6 fetch/execute steps. It does one iteration per step with RIP held, plus one more at rcx=0 before RIP advances. Kraken takes one step. This is consistent with step_sim's `∃ n`.

## Fault injection (the step comparison is not vacuous)
- `swap` with code byte 1 patched from 0x31 (xor) to 0x29 (sub). R's code clause compares σ with the same patched bytes, so R(s0,σ0) still holds.
  - Step 1 reports: `RegsAgree.rax: kraken 0x3333… x86 0xeeee…ef`, FlagsAgree.cf, .pf and .sf.
  - Trace: results/fault-injection-swap.trace.jsonl.
- Caveat on test power: the first attempt patched xor into add (0x01). Nothing was detected, because 0x1111…+0x2222… = 0x1111…^0x2222… (no carries) and the flags coincide. Concrete runs from one state are weak at telling similar instructions apart.

## Which clauses were hard to satisfy, and why
1. **The code clause of MemAgree needs real encodings and a matching Layout.**
   - Kraken has no code in memory and lets instrSize be arbitrary. I took the sizes from GNU as through marker labels.
   - Kraken's printer prints `nop n` as `nop n`, which GNU as reads as `nopl` with an absolute memory operand (8 bytes). I print `.nops n` instead. That is the only deviation from Kraken's printer.
   - Kraken prints `movabsq $imm64` as `movq $imm64`; GNU as still chooses the 10-byte movabs. It was harmless here.
   - A verified encoder is still needed for the theorem itself (decision 2).
2. **Rodata and data directives (p7, keccak_f).**
   - These programs read data that lives in the program (data directives). For Kraken to load it, it must be in dmem. It is then ∈ dom dmem, which R allows, because only *instruction* bytes must be ∉ dmem.
   - With rodata placed after the function, or a `.long` placed between instructions in p7, the code/data disjointness held.
   - R does not tie those dmem bytes to the encoded data-directive values. That is the loader's job, and Kraken's own p7_correct assumes it as `h_mem`.
   - I checked it here as information only: `loader_vs_dmem_diff = []` for p7 and keccak_f.
   - For corpus code, rodata has to be pulled *into the Program*: extract_fn.py turns `.ascii` into `.quad` words under a local label. Otherwise rip-relative references to `.Lanon.*` do not resolve, because Kraken labels must belong to the program.
3. **Partial memory on both sides.**
   - x86isa throws OutOfMemoryRange on any unloaded byte, and Kraken gives False on any access outside dmem. So the stack mapping must cover everything touched, including the SysV red zone below rsp (keccak_f writes -48(%rsp) … before `subq $112`).
   - x86isa did not fetch past the last instruction byte.
   - σ legitimately owns more memory than dmem, namely the code: sigma_mem_bytes = dmem_bytes + instruction bytes.
4. **Canonical addresses and memKey.**
   - All addresses are in the lower half. memKey is the low 48 bits zero-extended (ApplicationLevelMemory.lean rvm08), so the higher canonical half would alias the lower half in x86isa's map.
   - Unverified: whether that matters for any program. It did not arise here.
5. **Stack setup.**
   - The return address must be in dmem at [rsp0] and must be canonical, outside the code, and never fetched (the run stops at ra).
   - Win64Spill's `movaps` needs rsp0 ≡ 8 mod 16 (procedure-entry alignment).
   - DF=0 is required by the SysV/Win64 call specs.
6. **UserMode64** was easy: it holds by construction from Smoke.lean's setup.
7. **Undefined values.**
   - Kraken leaves AF undefined for and/or/xor/test, which is correct per the SDM, so AF is a wildcard on almost every logic instruction.
   - Kraken also leaves OF undefined for rotate/shift counts ≠ 1, and SF/ZF/AF/PF undefined for mul/imul.
   - The mask approach is correct only if each `undefined` value is written directly into a field. I checked this in Semantics.lean (lines 642, 778–917, 929): flags, StatusFlags, or a register result.

## Issues hit and how they were fixed
- The nightly toolchain was missing; I installed it with elan. The Kraken copy built in about 3 min.
- The Examples.lean programs are private (a module without `public section`). A non-module `lean --run` script cannot see them. `import all` from a module file fails, because the interpreter finds no IR. So I copied their source text verbatim and elaborated it with the same `⸨prog|⸩` elaborator.
- Std.ExtHashMap cannot be enumerated, so dmem is serialised over an explicit domain.
  - The initial domain comes from candidate regions, checked against `dmem.size`.
  - At every step, the dmem size of all three oracle results is compared with the domain (`domain_kept`). It was kept everywhere.
- Under `#eval`, stdin is empty and `IO.println` is collected as messages. I used /dev/stdin and /dev/stdout handles instead.
- Kraken's runtime parser rejects tabs. extract_fn.py normalises whitespace.
- Large `.quad` values are emitted signed so they fit Kraken's Int64.

## What is unverified / limits
- These are single concrete runs from one initial state per program, not a proof of step_sim.
- x86isa was tested only with trivialChoiceSource. Kraken covering other choice sources is untested.
- The wildcard mask is a 3-oracle heuristic, although it is backed by the code inspection in item 7.
- The encodings are from GNU as, not from a verified encoder. I did not cross-check them against hardware or SDE.
- Kraken- or x86isa-shared bugs are invisible here. The Python postconditions (including reference Keccak) add an independent check of the final values for these runs only.
- No SSE arithmetic, AVX, SHA, or string instructions with DF=1 were exercised. The only vector instruction was movaps. Those are out of x86isa's slice or untested.
- Larger leanVM functions (xmss_verify, sphincs_verify, wots_leaf) were not tried.
- R's "data directives unconstrained" choice means R does not guarantee that rodata in dmem equals the encoded data. That is a loader hypothesis for program-level theorems.
