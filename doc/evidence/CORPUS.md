# CORPUS: can real programs satisfy `Supported p`, `Encodable p` and `R`?

Agent: CORPUS. Date: 2026-12-07. Artefacts: `/home/devops/riscv-fuzz/kraken-refinement/corpus/`. It has a README
with the provenance of every program and every flag. Nothing is committed.
Scratch: `$RUN/corpus-work/`, where `$RUN` is this directory. It holds:
- `kraken-up`: a copy of /home/devops/riscv-fuzz/kraken at 566929d1;
- `kraken-fork`: kevaundray/kraken at 6930e39c7;
- `leanvm`: a copy of the leanVM checkout;
- `oldvm`.

## 0. Bottom line

- **Instruction-level support is not vacuous for the programs we care about.** The leanVM-faithful build gives
  these numbers, counting `Supported` = Kraken parses the line and has semantics ∧ the x86isa slice has a
  semantic function:

  | program | Supported, fork 6930e39 | core functions fully Supported |
  |---|---|---|
  | XMSS verify | 1803/1803 instructions | 8/8 |
  | SPHINCS verify | 3047/3047 instructions | 6/6 |
  | leanDA `verify_cell` | 1568/1568 instructions | 5/5 |
  | historical no_std leanVM verifier | 15769/15769 instructions | 137/137 |
  | current `crates/verifier`, no_std port | 59030/59096 (99.9%) | 139/161 |

  The 66 misses in the current verifier are 38 `bsr`, 13 `div`, 4 `rep bsf` (= TZCNT encoding), 6
  `rep;movsq (%rsi),%es:(%rdi)` (a syntax gap only) and 5 inline `ud2`.
- **Against upstream Kraken 566929d1** (the one CONTEXT pins), the same programs are 97.0–99.8% Supported.
  Only 3/9 signature core functions are fully Supported in the faithful build, and 5/9 after GOT relaxation.
  Upstream fails only on syntax and on two
  instructions:
  - `callq *%reg` with the AT&T star: upstream accepts only `callq %reg`;
  - `sym@GOTPCREL(%rip)`;
  - `bt` and `bts`: absent upstream.

  These are exactly the fork's 4 commits on top of bf9a5e33.

  **The theorem must either target the fork's syntax and semantics or add these three.**
- **Nothing in the corpus needs `fs`/`gs`, syscalls, self-modifying code, external calls or SSE.** The R blockers
  that remain are all *satisfiable conditions on the initial state or layout*, not impossibilities:
  - rodata, GOT slots, `.bss`, jump tables and vtables must be in `dmem` (in leanVM's proofs they already are);
  - the stack, including the red zone, must be in `dmem`;
  - the encoder must handle Kraken's `.align` (`nopalign`) pseudo-instruction, layout-dependent RIP-relative
    displacements, and indirect calls.
- **The flags are what keep programs in scope.** `-C target-feature=-sse,-sse2` is essential: leanVM already uses
  it. If SSE is left on, Supported falls to 85.0%. `target-cpu=x86-64-v3` gives 75.7% and `-v4` 57.9%. leanVM's
  `.cargo/config.toml` uses `target-cpu=native`, which on this host means AVX-512, SHA-NI and BMI2.

## 1. How leanVM generates faithful x86-64 assembly (PR #989 → #990 → #992)

Sources: `gh pr view {989,990,992} --repo leanEthereum/leanVM`, and the checkout at 554e31c203
(feat/xmss-asm-host-migration). The files are `formal/lean_sig_asm/rustc/{build.sh,rust-toolchain.toml,*.rs,ingest/*}`,
`formal/elf/RustcIngest/*.lean`, `formal/lean_sig_asm/run/*.py`, and the historical
`formal/native/rustc/build.sh` at 4954b00c03.

- **rustc** `1.99.1 (58cf8f9c3 2026-10-13)`, LLVM 23.1.1. Built with plain rustc, not cargo, so that metadata and
  paths are stable and `.cargo/config.toml`'s `target-cpu=native` is not applied.
- **Flags**: `--edition 2024 --target x86_64-unknown-linux-musl -C target-cpu=x86-64 -C opt-level=3
  -C codegen-units=1 -C panic=abort -C debuginfo=0 -C debug-assertions=no -C overflow-checks=no
  -C llvm-args=-align-all-functions=4 -C target-feature=-sse,-sse2`, plus `--remap-path-prefix` (×4), and
  `-C metadata=<crate>` for each crate.
- **Not a flag: no_std.** The entry crate `signatures.rs` is `#![no_std] #![no_builtins]`. The dependencies
  (`keccak256`, `lean_xmss`, `lean_sphincs`) are no_std when their `std` feature is off, which it is with plain
  rustc.
- **LTO**: `-C lto=fat` on the staticlib entry, with `--emit link=…,asm=…`. Measured: `--emit asm` alone runs no
  LTO and gives a 4-function file.
- **Relocation model**: target default (PIC, static-pie musl). **Code model**: small. **Red zone**: on (musl).
  **Panic**: abort; the `ud2` panic handler and trapping allocator are in `runtime.rs`.
- **Historical VM verifier**: target `x86_64-unknown-none`. Its spec, from `--print target-spec-json`:
  `"code-model": "kernel"`, `"disable-redzone": true`, `"features": "-mmx,-sse,…,-avx2,+soft-float"`.
- **asm → Kraken Program** (`RustcIngest/Core.lean`, `X64.lean`, the elaboration-time `ingest_x64`):
  - It splits functions between the `.Lfunc_begin`/`.Lfunc_end` labels and keeps those reachable from the entry.
    The 3 `core` panic entries are not entered; each becomes a `.byteArray [0x0f,0x0b]` trap.
  - It renames local labels, drops `.cfi_*`, and turns `.p2align k` into `.align 2^k`, which is the Kraken
    `nopalign` pseudo-instruction.
  - Each line is parsed with `Kraken.X64.Parser.parse`. A `label+N` addend is stripped before parsing and re-added
    afterwards.
  - The data labels the code reaches become `rodata` (`.byteArray` chunks of ≤ 256 bytes, and `.word`
    directives), appended after the code and the traps.
- **ELF checks**:
  - `ingest/faithful.sh` prints the ingested Program and assembles it, and rustc's `.s`, with clang. `compare.py`
    requires the same bytes and relocations per function, and the same data contents for the data that
    relocations target.
  - `run/check-linked-elf.py` matches a linked ELF against the reference `.o`. It **rejects GOTPCRELX relaxation**
    and requires `memcpy`/`memset` to be `STB_LOCAL`.
  - `run/elf_witness.py` produces a Kraken `Host` from the ELF.
- **Rodata, relocations and external calls in the proofs**:
  - Rodata is read through `dmem`. `NativeRustcX64/KeccakF/Round.lean:38` assumes `BytesAt m.dmem rcAddr rcBytes`.
  - GOT slots are `Labels.gotSlot`. `formal/elf/Elf/X64/Spec/Got.lean:22` `GotAt` assumes
    `BytesAt m.dmem (gotAddr l) (label l)`.
  - `memcpy`/`memset` are defined in `mem.rs`, so there are **no external calls**.
- **Kraken fork note.** The fork's `step1` takes an arbitrary `[labels : Labels]` instance, which now has a
  `gotSlot` field, and `Executable.step` takes `labels` explicitly. Upstream derives labels from the executable.
  The fork's `lean-toolchain` is `nightly-2026-09-21`; leanVM's `formal/elf` builds it under `v4.36.0`. This bears
  on open decision 10: a refinement theorem stated against upstream `step1` would not directly apply to leanVM's
  proofs.

**Reproduction (evidence).** `corpus/build.sh` rebuilds the corpus from the checkout:
```
4cd020e3e8a62db52b36b19e707f1f2eb709b3413bbc1edc90537debb7a7b1d0  asm/signatures-x86_64.s      (leanVM pin)
4cd020e3e8a62db52b36b19e707f1f2eb709b3413bbc1edc90537debb7a7b1d0  signatures-faithful.s        (built)
40a3122855a3f5fdd86b44f13421d0b8de791951071735599da6dad79ff42812  vm/asm/vm-x86_64.s           (pin @4954b00c03)
40a3122855a3f5fdd86b44f13421d0b8de791951071735599da6dad79ff42812  oldvm-none.s                 (built)
```
leanVM's own `rustc/build.sh`, run in a copy, also printed the pinned hashes.

## 2. Corpus

Details are in `corpus/README.md`. All files are in `corpus/asm/`; sizes 47 KB – 1.6 MB.

| program | what | liberty |
|---|---|---|
| signatures-faithful | XMSS + SPHINCS verify, leanVM's flags | none (byte-identical) |
| da-faithful | leanDA `verify_cell` + 2 helpers copied verbatim, over leanVM `keccak256` | copy instead of building `lean_da`, whose std deps on the prover NTT and `tracing` the check never calls; bump allocator for the `Vec` in `as_bytes` |
| verifier-none / verifier-musl | `crates/verifier::verify_execution` behind `leanvm_verify(bytecode, len, public_input, proof, len)` | mechanical no_std+alloc port (`corpus/patches/verifier-no_std.sh`, no body changes); 64 MiB `.bss` bump allocator; `memmove`/`memcmp`/`bcmp` in `mem.rs` style |
| oldvm-none | historical purpose-written allocation-free verifier (OLD protocol) | none (byte-identical) |
| `*.relaxed` | the 5 above with GOTPCRELX relaxation (`relax.py`) | not leanVM-faithful: their ELF check rejects it |
| signatures-static / -sse / -v3 / -v4 | counterfactual flag sets | analysis only |
| kraken-examples (20) + asm_tests (67) | every `⸨prog\|…⸩` in `Kraken/X64/Examples/**`, `X64/TacticsTests.lean`, and `X64/Test/asm/*.S` (upstream 566929d1) | none |

The prover is excluded. Every crate built no_std; no std fallback was needed.

## 3. Static scope analysis

Method: `corpus/analysis/run.sh`, which runs `analyze.py` and Kraken's own parser.
- Every unique instruction line, normalised as RustcIngest does (30,835 lines), is parsed by
  `Kraken.X64.Parser.parse` in **both** Krakens: the `parselines` exe, `corpus/analysis/ParseLines.lean`.
- K = the parse succeeds and the `Instr` form has no `unimplemented` branch. The fork's only one is 8-bit `bt`/`bts`;
  there are no AVX nonmem cases here.
- X = the x86isa slice:
  - a mnemonic table maps each mnemonic to its x86isa semantic function;
  - each such function is checked to be **defined** in `sail-x86-from-acl2/output/*.sail` and **called from a
    dispatcher**;
  - three-byte 0F38/0F3A legacy maps, EVEX, SSE FP arithmetic, `punpck`/`psll`/`psrl`/`pmovmskb`/… (the
    `auxiliary.sail` stubs), SHA and x87/MMX are out.
- S = K ∧ X.
- Core functions are those reachable from the entries by direct reference, without entering the panic entries, as
  RustcIngest does.

### 3.1 Summary (core functions only)

Full tables: `corpus/analysis/results/SUMMARY.md`. Per program, with per-function and operand-form histograms:
`results/<program>.md`.

| program | fns file (core) | core instrs | K up | K fork | X slice | S up | S fork | fully-S core fns (fork) |
|---|---|---|---|---|---|---|---|---|
| signatures-faithful | 14 (9) | 4003 | 97.0% | 100.0% | 100.0% | 97.0% | 100.0% | 9/9 |
| signatures-faithful.relaxed | 14 (9) | 4003 | 98.2% | 100.0% | 100.0% | 98.2% | 100.0% | 9/9 |
| da-faithful.relaxed | 14 (5) | 1568 | 100.0% | 100.0% | 100.0% | 100.0% | 100.0% | 5/5 |
| verifier-none.relaxed | 176 (161) | 59096 | 99.6% | 99.9% | 100.0% | 99.6% | 99.9% | 139/161 |
| verifier-musl.relaxed | 174 (159) | 58951 | 99.6% | 99.9% | 100.0% | 99.6% | 99.9% | 138/159 |
| oldvm-none.relaxed | 137 (137) | 15769 | 99.5% | 100.0% | 100.0% | 99.5% | 100.0% | 137/137 |
| signatures-sse | 14 (9) | 3908 | 82.4% | 85.0% | 94.6% | 82.4% | 85.0% | 5/9 |
| signatures-v3 | 14 (8) | 3565 | 77.1% | 78.7% | 86.8% | 74.1% | 75.7% | 1/8 |
| signatures-v4 | 14 (8) | 3977 | 60.1% | 61.6% | 64.1% | 56.4% | 57.9% | 1/8 |
| Kraken examples (20 files) | – | 89 | 100% | 100% | 100% | 100% | 100% | 20/20 files |
| Kraken asm tests (67 files) | – | 1167 | | | | 1081 (92.6%) | 1081 (92.6%) | 48/67 files |

The asm tests that are not fully Supported exercise exactly the out-of-slice features:
- PSHUFB, PALIGNR, PBLENDW, SHA256*;
- AVX-512 (`vmovdqu32`, `vpternlogd`, `vprord`, `vpsrld`, `vpaddd`-EVEX);
- SSE FP (`addps`/`subps`);
- VEX `vmovd`/`vmovq`;
- ADCX/ADOX (legacy 0F 38 map: `three_byte_opcode_decode_and_execute` is a model-error stub, even though
  `x86_adcx_adox` is translated).

### 3.2 Per verification entry (fork, GOT-relaxed build)

| entry | core fns | instrs | S fork | S upstream | fully S (fork) |
|---|---|---|---|---|---|
| `xmss_verify` | 8 | 1803 | 100.0% | 99.3% | 8/8 |
| `sphincs_verify` | 6 | 3047 | 100.0% | 98.0% | 6/6 |
| `da_verify_cell` | 5 | 1568 | 100.0% | 100.0% | 5/5 |
| `leanvm_verify` (current verifier) | 161 | 59096 | 99.9% | 99.6% | 139/161 (upstream: 117/161) |
| `leanvm_verify` (historical VM) | 137 | 15769 | 100.0% | 99.5% | 137/137 |

Signature core functions, with instructions / S fork / S upstream:

| function | instrs | S fork | S upstream |
|---|---|---|---|
| `sphincs_verify` | 2200 | 2200 | 2139 |
| `keccak_f` | 614 | 614 | 614 |
| `wots_leaf` | 563 | 563 | 554 |
| `xmss_verify` | 212 | 212 | 212 |
| `LayerSignature::read` | 181 | 181 | 179 |
| `Hasher::update` | 102 | 102 | 101 |
| `Hasher::finalize` | 82 | 82 | 82 |
| `memcpy` | 25 | 25 | 25 |
| `memset` | 24 | 24 | 24 |

The upstream misses in the relaxed signatures are 66 × `callq *%reg` (star syntax) and 7 × `bt` (`btl`/`btq`).
In the faithful file there are also 29 × `movq sym@GOTPCREL(%rip),%r` and 17 × `callq *sym@GOTPCREL(%rip)`.

The current verifier's 22 functions that are not fully Supported, with the unsupported instructions in each:

| function | instrs | unsupported |
|---|---|---|
| `leanvm_verify` | 4255 | bsr 8, rep bsf 2, rep movsq 3 |
| `bus::verify_bus_balance` | 3401 | bsr 2, rep movsq 1 |
| `ring_switch` | 2598 | rep movsq 1 |
| `keccak::open` | 1619 | div 1, bsr 1 |
| `keccak::verify_layer` | 1414 | div 1 |
| `keccak::verify_keccak` | 1170 | div 1, bsr 3 |
| `transcript::sumcheck` | 535 | bsr 2 |
| `Transcript::merkle` | 302 | rep bsf 1 |
| `whir::sample_queries` | 198 | rep bsf 1, div 1 |
| `multilinear::stack_offsets` | 115 | bsr 1 |
| 4 stable `drift::sort` instances | ~400 each | div 2, bsr 5 each |
| 5 `quicksort` instances | – | 1 inline `ud2` each |
| `ipnsort`, a `Zip::new`, a `Vec::from` | – | 1–2 each |

Source of the misses:
- `bsr` comes from `ilog2`/`leading_zeros`;
- `div` from non-constant `/` and `%`;
- `rep bsf` from `trailing_zeros` (LLVM's TZCNT-compatible encoding F3 0F BC; BSF and TZCNT agree for non-zero
  inputs);
- the inline `ud2` from `core::intrinsics::abort`/`unreachable`. RustcIngest only traps whole panic *functions*,
  so an inline `ud2` would fail ingestion.

### 3.3 Mnemonics (faithful signature build, core and panic functions)

Generated in `corpus/analysis/results/signatures-faithful.md`:

```
movq:1756 xorq:482 movl:228 leaq:220 callq:164 addq:138 cmpq:95 movzbl:89 movb:83 andq:66 xorl:64 rolq:58
notq:50 pushq:48 popq:40 jne:37 shrq:36 je:36 subq:32 jmp:28 xorb:17 testq:16 jae:15 jb:12 bswapl:12 andb:12
shlq:11 incq:11 shll:10 cmoveq:10 cmovbq:10 retq:9 orl:8 movabsq:8 testb:6 setb:6 orb:6 movw:6 imulq:6 btl:6
andl:6 leal:5 addl:5 addb:5 shrl:4 shrdq:4 shlb:4 notb:4 bswapq:4 testl:3 shrb:3 ud2:2 setne:2 sete:2 orq:2
jbe:2 ja:2 cmpb:2 subb:1 notl:1 movzwl:1 incb:1 cmpl:1 cmovneq:1 cmovel:1 cmovaeq:1 btq:1
```

The verifier adds `imulq` (1486), `shldq`, `sbbq`/`adcq`, `mulq`, `cmov*`, `bsrq`, `div*`, `rep movsq`, `negq`
and `sarq`. These are general-purpose only: **no SSE/AVX instruction appears in any leanVM-flag build**.

### 3.4 Blockers and conditions for R (instruction occurrences in core functions)

| program | GOT | ind. call/jmp | fn addr taken | rodata refs | bss/data refs | abs addr | fs/gs | ext call | `.align` | red zone | rep | jump tables | fns in data (vtables) | largest frame |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| signatures-faithful | 46 | 66 | 0 | 4 | 0 | 0 | 0 | 0 | 32 | 115 | 0 | 0 | 0 | 21632 B (SPHINCS, unrolled probes) |
| signatures-faithful.relaxed | 0 | 66 | 29 | 4 | 0 | 0 | 0 | 0 | 32 | 115 | 0 | 0 | 0 | same |
| da-faithful.relaxed | 0 | 0 | 0 | 2 | 1 | 0 | 0 | 0 | 7 | 115 | 0 | 0 | 0 | 440 |
| verifier-none.relaxed | 0 | 142 | 31 | 65 | 128 | 0 | 0 | 0 | 1058 | 0 | 10 | 2 | 16 | probes of 4096 |
| oldvm-none.relaxed | 0 | 45 | 20 | 24 | 0 | 0 | 0 | 0 | 192 | 0 | 0 | 0 | 0 | probes of 4096 |
| signatures-static | 46 | 66 | 0 | 0 | 0 | 3 | 0 | 0 | 32 | 122 | 0 | 0 | 0 | same |

Each kind, and what it demands of R, `Encodable` or the layout:

- **fs/gs (TLS, stack protector), syscalls, external calls: none** in any rustc build. This is because of `no_std`
  and the locally defined `mem*`. A std build would bring in `%fs` TLS and syscalls: those are the hard blockers,
  and this is why no_std matters.
- **GOT** (46 in signatures, ≈200 in the verifier: the libcalls `memcpy`/`memset`/`memmove`/`bcmp`).
  - Upstream Kraken can't parse `@GOTPCREL` at all.
  - With the fork, R is satisfiable if `dmem` holds each 8-byte slot equal to the callee's label address, as
    leanVM's `GotAt` already assumes. The slot address comes from `Labels.gotSlot`, which is not part of the
    program, so R must relate it too.
  - Relaxing removes all of them.
  - **Measured:** neither `-C relocation-model=static` nor `-C relro-level=off` removes them under fat LTO; a toy
    without LTO does lose them. The likely cause is `RtLibUseGOT` merged in from the prebuilt `core` bitcode
    (labelled **inference**).
- **Indirect calls/jumps.**
  - `callq *%reg` (after `leaq fn(%rip)`, LLVM hoisting a function address into a register);
  - vtable calls `callq *24(%rax)` and jump tables `jmpq *%rax` in the verifier: 2 `.LJTI`, 16 functions named in
    data words.

  Both Kraken (`RelRegOrMem.reg`/`.mem`) and x86isa (FF /2, FF /4) have them. For R, the vtable and jump-table
  words must be in `dmem` with **layout-dependent values** (label addresses or differences).
- **Rodata reads.** All are RIP-relative `leaq .Lanon…(%rip)` followed by an indexed load: keccak RC (192 B), the
  SPHINCS layer table, and the verifier's tables. The bytes are `.byteArray` directives in the Program **and must
  also be in `dmem`** at the same addresses, because Kraken code is not memory, and a load from a non-`dmem`
  address is `nonmem_load`, i.e. False. R's "data directives unconstrained" choice is therefore fine for
  soundness, but the non-vacuity witness must put rodata into `dmem`. R's clause "instruction bytes ∉ dom dmem"
  applies to instructions only, so it does not conflict. Kraken's own example `p7` reads a `.long` in the code
  section (`movl size(%rip)`). That needs the same treatment: the directive's address is in `dmem`.
- **`.bss`**: the bump arena and cursor in the verifier and DA, 64 MiB + 8 B, all of which must be in `dmem` from
  the start (dom is invariant).
- **Absolute addresses**: 0 in PIC builds. 3 in `signatures-static` (`.Lanon…(,%rdx,8)`). Upstream parses this
  form too. It needs the layout below 2^31, and an encoder that writes absolute label values.
- **`.align` (Kraken `nopalign`)**: 32 in signatures, ≈1050 in the verifier. `Encodable` must emit padding of
  exactly the layout-chosen size as NOPs (x86isa `x86_one_byte_nop` and `two_byte_nop`, 0F 1F, are in the slice),
  or the analysis must allow zero-size padding. PR #992 already relies on zero-byte `.align 16` via
  `instrByteLen`.
- **Red zone**: keccak_f writes 115 times below `%rsp` on musl. There is none on `x86_64-unknown-none`. That stack
  area must be in `dmem`.
- **Stack**: SPHINCS needs 21,632 B (its contract says 22,304 including callees and the return address). The
  verifier and the old VM use 4 KiB probe steps. All of it must be in `dmem`.
- **`rep movsq`** (verifier, 10, from `Vec` clones and struct moves): Kraken runs one step to completion; x86isa
  runs one iteration per step, so n > 1 (decision 6). Fine.
- **Alignment-checked SSE moves**: none in leanVM-flag builds (358 with SSE on).
- **Self-modifying code**: no rustc-built instruction reads or writes a `.text` label (0 non-`lea` RIP-relative
  references to `.text`). Kraken's `p7` is the only code-section data read, and it is a read.
- **UserMode64**: no instruction in the corpus touches control registers, MSRs, segments or flags beyond the
  arithmetic flags and DF. With AC = 0, unaligned GPR accesses are fine.

## 4. Recommendations

1. **Keep leanVM's flags exactly.** Above all `-C target-feature=-sse,-sse2` (or `x86_64-unknown-none`), with
   `target-cpu=x86-64`, `panic=abort`, fat LTO, one codegen unit, `no_std` + `no_builtins`, and locally defined
   `mem*`.
   - Each is load-bearing: SSE on loses 15 points of Supported; v3/v4 lose 24–42; std brings `%fs` and syscalls.
   - Never let `.cargo/config.toml`'s `target-cpu=native` apply.
2. **Target the kevaundray fork's Kraken (6930e39), or port its parser and semantics delta.** Upstream misses:
   - `*`-target syntax;
   - `@GOTPCREL`;
   - `bt`/`bts`.

   leanVM's proofs are stated against the fork's `step1` with explicit `Labels`/`gotSlot`. This is evidence for
   decision 10, the v4.36.0 + fork option. The upstream refinement would still cover the relaxed signatures at
   98.2% and DA at 100%, but not the programs leanVM actually proves.
3. **Treat the GOT in R explicitly, or relax it.**
   - Faithful to leanVM: relate `Labels.gotSlot l` slots in `dmem`, as `GotAt` does.
   - Simpler but not leanVM-faithful: GOTPCRELX relaxation (`relax.py`). `-C relocation-model=static` does not
     help under LTO and introduces absolute addressing: don't use it.
4. **The non-vacuity witness and R must put into `dmem`** the rodata, the GOT slots, the jump-table and vtable
   words, `.bss`, and the whole stack including the red zone. R's pointwise memory clause already allows this.
   Consider stating, as a lemma, that data-directive bytes equal `dmem` at their addresses, for usability.
5. **`Encodable` must cover**:
   - `nopalign` (layout-sized NOP padding, or size 0);
   - RIP-relative label displacements;
   - `callq/jmpq *reg|mem`;
   - `movabsq`;
   - 8/16/32/64-bit operand forms with REX.

   It does not need SSE/VEX/EVEX for the leanVM programs.
6. **To lift the current verifier to 100%**, the `Supported` intersection lacks only 4 instruction kinds:
   - DIV (8/32/64);
   - BSR;
   - BSF/TZCNT (`rep bsf`);
   - inline `ud2`.

   All four are in the x86isa slice (`x86_div`, `x86_bsr`, `x86_bsf`/`x86_tzcnt`; ud2 is #UD). Adding DIV and BSR
   to Kraken, and an ingestion rule for inline `ud2` as a trap, would cover it; rewriting
   `rep;movsq (%rsi),%es:(%rdi)` to `rep movsq` is a textual fix in ingestion.

   Alternatively, use the historical no_std VM verifier, which is 100% Supported but an old protocol.
7. Prefer `x86_64-unknown-none` for a no_std verifier: no red zone, soft-float. Its `kernel` code model produced
   no absolute addressing here, because PIC is the default.

## 5. What is unverified (read before relying on numbers)

- **X is a mnemonic-level table**, cross-checked only for definition and dispatch of the named Sail function.
  - It does not check each operand-size, prefix or addressing form against x86isa.
  - It does not check that the dispatcher reaches the function for that exact opcode: the VEX dispatch for
    BMI/AVX, and the `pcmpeq` SSE case, were not traced.
  - The concrete-execution agent should confirm on real bytes.
- **K checks only the parse plus the absence of `unimplemented`** for the parsed form. Kraken semantics were not
  executed, and `undefined` results and runtime `False` paths (nonmem loads, `gp_unaligned`) are not assessed.
- Reachability is by direct reference. Functions named in data words (vtables, function-pointer tables) are added
  as extra roots, which over-approximates indirect reachability. In the verifier that adds 18 functions (16 named in data words, plus their callees), all fully
  Supported: the `Box<dyn Fn>` closures of `walk`/`verify_whir` and `String`'s `fmt::Write`. Jump-table targets
  are local labels, so they are inside their function.
- The verifier no_std port and the bump allocator were **compiled but not run**: no test vectors were executed.
  Neither were the DA copy or the relaxed files: those assemble with GNU as 2.42 after stripping `.file`/`.loc`,
  but were not linked or run.
- clang is not installed, so leanVM's `faithful.sh` and `check-linked-elf.py` were not re-run. Byte identity of
  `signatures-faithful.s` and `oldvm-none.s` with the leanVM pins **was** verified by sha256.
- The `RtLibUseGOT` explanation for the persistent GOT is an inference; the measurement itself is verified.
- The stack figures come from `subq $N,%rsp` and leanVM's documented contract, not from a call-graph stack
  analysis.
- Kraken examples were taken from upstream 566929d1. The fork lacks `Memcpy.lean` and `CallConv/*`, and its
  `Examples.lean` differs slightly; the fork's examples were not extracted separately.
