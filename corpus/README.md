# x86-64 program corpus for the Kraken ↔ x86isa refinement theorem

This is the corpus of real programs that the theorem's hypotheses (`Supported p`, `Encodable p`, and the relation
`R`, including `UserMode64` and the memory clauses) must be satisfiable for. It also holds a static scope analysis
of each program. The findings and their evidence are written up in
`$RUN/CORPUS.md` (`$RUN` = `$SCRATCH/lifecycle-design`, where `$SCRATCH` is the development
session's scratch directory, outside the repository and not kept).

## Layout

| path | what |
|---|---|
| `build.sh` | builds every assembly file in `asm/` from a leanVM checkout (read only). Pins `asm/SHA256SUMS` |
| `relax.py` | the linker's GOTPCRELX relaxation, applied to assembly text (a liberty, see below) |
| `src/` | entry crates written for this corpus: `verifier_entry.rs`, `da_entry.rs`, `bump.rs` (allocator + panic handler), `mem_extra.rs` (`memmove`/`memcmp`/`bcmp`) |
| `patches/verifier-no_std.sh` | the mechanical `no_std` + `alloc` port of a copy of `crates/verifier/src` |
| `asm/*.s` | the corpus (AT&T, rustc's `--emit asm`). `*.relaxed.s` files are derived by `relax.py` |
| `kraken-examples/` | every `⸨prog\| … ⸩` block of Kraken's `Kraken/X64/Examples/**` and `X64/TacticsTests.lean`, one `.s` file each, plus `asm_tests/` (the 67 files in `Kraken/X64/Test/asm/*.S`), from AeneasVerif/kraken 566929d1 |
| `analysis/analyze.py` | the static scope analysis (histograms, the Kraken/x86isa/Supported classification, R blockers, reachability) |
| `analysis/run.sh` | runs it: collects unique instruction lines, parses them with both Krakens, writes `analysis/results/` |
| `analysis/ParseLines.lean` | the `parselines` executable: `Kraken.X64.Parser.parse` on each line, printing the `Instr` term |
| `analysis/extract_kraken_examples.py` | extracts `kraken-examples/` |
| `analysis/results/SUMMARY.md` | one row per program; per-program reports in `analysis/results/<program>.md`, plus `summary.json` |
| `build/` | scratch (gitignored): the source tree, the rlibs and static libraries, the parser outputs |

## The method copied: leanVM PR #989 → #990 → #992

leanVM's `formal/lean_sig_asm/rustc/build.sh` (branch `feat/xmss-asm-host-migration` at 554e31c203) does the
following:
- Toolchain: `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, LLVM 23.1.1 (`rust-toolchain.toml`, profile minimal).
- Plain `rustc`, not cargo. Every crate gets `-C metadata=<name>`. Source paths are relative to the repository, and
  the sysroot and output paths are remapped. Nothing is incremental. The repository's `.cargo/config.toml`
  (`-C target-cpu=native`) is deliberately not applied.
- Flags: `--edition 2024 -C target-cpu=x86-64 -C opt-level=3 -C codegen-units=1 -C panic=abort -C debuginfo=0
  -C debug-assertions=no -C overflow-checks=no -C llvm-args=-align-all-functions=4 -C target-feature=-sse,-sse2`.
  `align-all-functions=4` is there because LLVM 23's `.prefalign` is unsupported by the harness's assembler.
- Target: `x86_64-unknown-linux-musl`. The default relocation model is PIC, the code model is small and the red zone
  is on. The historical VM verifier used `x86_64-unknown-none` instead: soft-float, `-mmx,-sse…,-avx2`, red zone
  disabled, code model `kernel`.
- `keccak256`, `lean_xmss` and `lean_sphincs` are built as rlibs. The entry crate
  `formal/lean_sig_asm/rustc/signatures.rs` (`#![no_std]`, `#![no_builtins]`) is built as a `staticlib` with
  `-C lto=fat` and `--emit link=…,asm=…`. Its parts:
  - `xmss_verify` and `sphincs_verify` wrappers;
  - `mem.rs`: a word-or-byte `memcpy`/`memset`, with empty `asm!` to stop unrolling;
  - `runtime.rs`: a trapping global allocator, and a `ud2` panic handler.
- The `.s` file is the artefact. rustc's object is not used, because under fat LTO rustc's object and assembly
  code generation differ. Note that `--emit asm` alone, without `link`, does not run LTO.
- **asm → Kraken Program**: `formal/elf/RustcIngest/{Core,X64}.lean`, the `ingest_x64` command, run at
  elaboration time.
  - It splits functions at `name:` + `.Lfunc_begin<n>:` … `.Lfunc_end<n>:` and takes those reachable from
    `<scheme>_verify`. It does not enter the panic entries (`panic_fmt`, `slice_index_fail`, `unwrap_failed`); each
    one becomes a 2-byte `.byteArray` trap (`0f 0b`).
  - It renames local labels, drops `.cfi_*`, and turns `.p2align k` into Kraken `.align 2^k`, which is the
    `nopalign` pseudo-instruction.
  - It parses each line with `Kraken.X64.Parser.parse` from the kevaundray fork. A `label+N` addend is stripped
    before parsing and put back afterwards.
  - Every data label the code reaches becomes `rodata`: `.byteArray` chunks and `.word` directives. A scheme's
    `code` is the core functions, then the traps, then the rodata.
- **ELF checks**:
  - `rustc/ingest/faithful.sh` prints the ingested Program back with Kraken's printer and assembles it and rustc's
    `.s` with clang. `compare.py` then requires identical bytes and relocations per function, and identical data
    contents for the data that relocations target.
  - `run/check-linked-elf.py` checks that a linked ELF holds the same bytes as the reference `.o`. It explicitly
    **rejects GOTPCRELX relaxation**, requires `memcpy`/`memset` to be `STB_LOCAL`, and requires each GOT slot to be
    `R_X86_64_RELATIVE` to the proved callee.
  - `run/elf_witness.py` emits a Kraken `Host` (flat sections, with `.word` gap fillers) from a linked ELF.
- **Rodata, GOT and external calls in the proofs**:
  - rodata is read from `dmem`. The proofs assume `BytesAt m.dmem rcAddr rcBytes`
    (`NativeRustcX64/KeccakF/Round.lean`), so the rodata directive's bytes must also be in `dmem` at the label's
    address.
  - GOT slots are `Labels.gotSlot l` addresses (`Host.gotSlot`, fork commit 6930e39). `GotAt`
    (`formal/elf/Elf/X64/Spec/Got.lean`) assumes `dmem` holds the 8-byte callee address there.
  - There are no external calls: `memcpy` and `memset` are defined in the entry crate.

## Programs and variants (`asm/`)

| file | source | flags beyond leanVM's common set | status |
|---|---|---|---|
| `signatures-faithful.s` | leanVM `signatures.rs` (XMSS + SPHINCS verify) | musl, `-sse,-sse2` | **byte-identical** to the committed `formal/lean_sig_asm/rustc/asm/signatures-x86_64.s` (sha256 `4cd020e3…d0`) |
| `signatures-static.s` | same | + `-C relocation-model=static -C relro-level=off` | evidence only: still 46 GOT uses (see "Findings"); RIP-relative rodata becomes 32-bit absolute |
| `signatures-sse.s` | same | musl, SSE left on (baseline x86-64) | counterfactual |
| `signatures-v3.s`, `-v4.s` | same | `-C target-cpu=x86-64-v3` / `-v4` (SSE on) | counterfactual for leanVM's `target-cpu=native` (this host: EPYC 9254, which has AVX-512, SHA-NI, BMI2, ADX) |
| `da-faithful.s` | `src/da_entry.rs`: leanDA's `verify_cell` + `mix_in_count` + `as_bytes`, **copied verbatim** from `crates/lean_da/src/commit.rs`, over leanVM's `keccak256` | musl, `-sse,-sse2` | liberty: copy, not the crate (see below) |
| `verifier-none.s` | `src/verifier_entry.rs` → `verifier::verify_execution` (crates/verifier, ported to `no_std`) | `x86_64-unknown-none` (leanVM's own VM target) | liberty: `no_std` port + bump allocator |
| `verifier-musl.s` | same | musl, `-sse,-sse2` | same |
| `oldvm-none.s` | the historical purpose-written no_std, allocation-free leanVM verifier `formal/native/rustc/vm` at 4954b00c03 (deleted by 5c25c15329) | `x86_64-unknown-none` | **byte-identical** to its committed `vm/asm/vm-x86_64.s` (sha256 `40a31228…42812`); an OLD protocol version, not `crates/verifier` |
| `*.relaxed.s` | each of signatures-faithful, da-faithful, verifier-none, verifier-musl, oldvm-none | + `relax.py` | liberty: GOTPCRELX relaxation |

The prover is excluded.

## Liberties taken, and why

1. **`no_std` port of `crates/verifier`** (`patches/verifier-no_std.sh`).
   - What changes: `#![no_std]` + `extern crate alloc`; `std::collections` becomes `alloc::collections` and every
     other `std::` becomes `core::`; an alloc prelude import is added to each file.
   - Function bodies are unchanged.
   - Why: the crate is `std` only, but uses nothing OS-specific (no threads, no I/O, no floats). Without the port,
     a std build would pull in the OS runtime (TLS via `%fs`, syscalls).
2. **Bump allocator over a static 64 MiB `.bss` arena** (`src/bump.rs`).
   - Why: the deployed verifier allocates (`Vec`, `Box<dyn Fn>`, `String` via `format!` in `layout.rs`). A static
     arena keeps every allocation inside one data object, which `dmem` can own from the start: `dom(dmem)` is
     invariant across Kraken steps.
3. **`memmove`/`memcmp`/`bcmp` in leanVM's `mem.rs` style** (`src/mem_extra.rs`).
   - Why: alloc and slice equality call them. leanVM's entry crate defines only `memcpy`/`memset`.
4. **leanDA: copying the 3 functions** of `verify_cell` instead of building `lean_da`.
   - Why: `lean_da` is `std` and depends on the prover's NTT (`stable_pcs`, `stable_primitives`) and `tracing` for
     encoding, which the check never calls.
5. **GOTPCRELX relaxation** (`relax.py`):
   - `movq sym@GOTPCREL(%rip), %r` becomes `leaq sym(%rip), %r`;
   - `callq *sym@GOTPCREL(%rip)` becomes `callq sym`;
   - `jmpq *sym@GOTPCREL(%rip)` becomes `jmp sym`.

   This applies only to symbols the file defines. Why: under fat LTO, rustc 1.99.1 calls libcalls through the GOT
   (`RtLibUseGOT`) whatever the relocation model or RELRO level. Upstream Kraken cannot parse `@GOTPCREL`, and the
   GOT puts an extra data object in `dmem`. This is what `ld` does on a static link, but leanVM's linked-ELF
   checker rejects it, so it is **not** leanVM-faithful. The faithful files are kept next to the relaxed ones.

   The rewrite also differs from the linker's in bytes: `ld` writes `addr32 call` (6 bytes) and `jmp; nop`, while
   this writes a 5-byte `callq`. Neither Kraken parses `addr32 callq`.
6. **Counterfactual flag sets** (`sse`, `v3`, `v4`, `static`) are built for comparison only.

Not taken, and why:
- `-C relocation-model=static`: it does not remove the GOT under LTO. It also turns RIP-relative rodata accesses
  into 32-bit absolute addressing (`.Lanon…(,%rdx,8)`), which needs a layout below 2 GiB and an encoder that
  evaluates absolute label addresses.
- `-Z build-std`: it would rebuild `core` without `RtLibUseGOT`. It needs nightly or `RUSTC_BOOTSTRAP`, and it
  rebuilds the sysroot.

## Reproducing

```sh
rustup toolchain install 1.99.1 && rustup target add --toolchain 1.99.1 x86_64-unknown-linux-musl x86_64-unknown-none
corpus/build.sh                     # ≈ 1 min; prints the two byte-identity checks
# The analysis needs Kraken twice, each with the parselines exe (do not edit the shared checkouts: copy them):
#   rsync -a --exclude .lake /home/devops/riscv-fuzz/kraken/ $RUN/corpus-work/kraken-up/        # 566929d1
#   git clone https://github.com/kevaundray/kraken $RUN/corpus-work/kraken-fork && git -C … checkout 6930e39c7
#   cp corpus/analysis/ParseLines.lean <each>/ ; append to <each>/lakefile.toml:
#     [[lean_exe]]  name = "parselines"  root = "ParseLines"  supportInterpreter = true
#   (cd <each> && timeout 3600 lake build parselines)    # ≈ 2 min each, nothing else to build
corpus/analysis/run.sh              # ≈ 3 min (≈ 31k unique lines × 2 parsers)
```

Assembling: GNU as 2.42 (this host) rejects rustc's DWARF-5 `.file 1 "dir" "file"` lines. With `.file`/`.loc`
removed, all 14 files in `asm/` assemble. leanVM assembles with clang, which this host does not have.
