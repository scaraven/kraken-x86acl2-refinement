# Encoder vs the real leanXMSS ELF

Checks `KrakenRefinement.Enc.encode` against the machine code of a real linked ELF, directive by
directive, for the eight x86-64 functions of leanVM PR #990 (`signatures-x86_64.s`, sha256
`4cd020e3…`). The Kraken programs are leanVM's own: `setup.sh` elaborates them with leanVM's
`RustcIngest` against this repo's Kraken fork, exactly as leanVM does.

```sh
./run.sh /path/to/leanVM/formal /tmp/work     # ~2 min; writes results/*.txt
```

On upstream Kraken (`scaraven/kraken@f714b538`, 2026-12-09), with leanVM `ae850bda`'s `formal/`
(the same `signatures-x86_64.s`), `run.sh` rewrites `results/` byte for byte.

Steps (`run.sh`):
1. Build two ELFs from the assembly, as `issues/2-elf-witness-align-drift/repro.sh` does:
   `xmss_llvm` (LLVM 23.1.1 MC via `rustc 1.99.1` `global_asm!`, `rust-lld --no-relax`) and
   `xmss_gnu` (GNU as 2.42, `ld --no-relax`).
2. `elf_insns.py` reads each ELF: the function symbols, every instruction's address and bytes
   (llvm-objdump boundaries), the Keccak round-constant table (found in `.rodata` by its
   contents; it is the local label `.Lanon.d9de…5`, which the linker drops), and the GOT slots of
   `memcpy`/`memset` (the `.got` words holding their addresses).
3. `Check.lean` (exe `check`) walks each Kraken program from its function symbol. Each
   instruction takes the next ELF instruction, whose address must be the current address; a
   `.nopalign a _` takes `(-addr) mod a` bytes of ELF padding; a label is the current address
   (function labels must equal their ELF symbols). Then for each instruction it tries the hints
   in a fixed order (default `{}` first, then single and paired changes) and accepts the first
   for which `encode L addr size hint i` equals the ELF bytes.

Results (`results/`):
* `llvm.txt` (LLVM ELF, `nops := .llvm`), `gnu.txt` (GNU ELF, `nops := .gnu`): per function,
  how many instructions match with the default hint, with another hint, and every mismatch.
* `llvm-long.txt`: negative control, only the all-32-bit hint. It must not match everywhere.
* `corrupt.txt`: negative control, one ELF byte flipped. Exactly that instruction must fail.
