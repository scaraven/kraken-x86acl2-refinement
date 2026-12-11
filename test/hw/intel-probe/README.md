# Intel probe kit (round 4, stage F)

Two questions about the proved sets that the AMD host (EPYC 9254, Zen 4) cannot settle, because
the answer depends on the CPU vendor:

* **(a) `bsr` with a zero source** (DESIGN.md §3.8, "Named idealisation"). Kraken and the model
  leave the whole 64-bit destination unchanged when the source is 0, also for a 32-bit
  destination; AMD documents this. Intel's SDM says the destination is undefined, and the Linux
  kernel (`arch/x86/include/asm/bitops.h`) quotes Intel as saying its CPUs write the old value with
  the upper 32 bits cleared.
* **(b) issue I-130** (`issues/130-kraken-sha-align-amd/`). Kraken raises #GP when the memory
  operand of `sha256msg1`, `sha256msg2` or `sha256rnds2` is not 16-byte aligned, as the Intel SDM
  text says (Type 4 exceptions); this AMD CPU completes them.

`probe.c` is self-contained (inline assembly, `<cpuid.h>`, nothing else) and must be run on an
Intel CPU by someone with access to one. It has not been run anywhere but the AMD host.

## Run

```
gcc -O1 -o probe probe.c && ./probe
```

Send back the whole output (41 lines on a CPU with SHA, 18 without).

## What it does

* CPUID: vendor, family/model/stepping, brand string, and the SHA bit
  (CPUID.(EAX=07H,ECX=0):EBX[29]). Part (b) runs only if the SHA bit is set (it prints
  `sha skipped` otherwise).
* (a): `bsr` and `bsf` at 16, 32 and 64 bits, register and memory source, source 0, destination
  preset to `0x1122334455667788`; prints the 64-bit destination register afterwards and ZF. A
  control row `bsr_32-reg-nonzero` (source 0x10000, expected `0x0000000000000010`) shows the
  32-bit write zero-extends as usual.
* (b): each SHA instruction with its memory operand at offsets 0, 1, 4, 8, 12, 15 from a 64-byte
  boundary, under a SIGSEGV/SIGBUS/SIGILL handler (Linux delivers #GP as SIGSEGV, signal 11).
  `ok same-as-aligned` means it completed and gave the result of the same 16 bytes read from an
  aligned copy; `fault signal N` means it trapped. A control row `pshufb-control` (legacy SSSE3,
  which faults at a misaligned offset on both vendors) shows the handler works: offsets other
  than 0 must say `fault signal 11`.

## Expected output on this host

`amd-epyc-9254.out` is the output on the AMD EPYC 9254 (family 0x19, model 0x11, stepping 1),
compiled with gcc 13 (`gcc -O1`): every zero-source `bsr`/`bsf` row leaves the destination at
`0x1122334455667788` with ZF = 1, every SHA row at every offset says `ok same-as-aligned`, and
`pshufb-control` faults at offsets 1-15.

## What an Intel output would mean

**(a), rows `bsr_32-reg-zero` and `bsr_32-mem-zero`** (the ones that matter for the theorems):

| destination after | meaning |
|---|---|
| `0x1122334455667788` | the CPU behaves as AMD, Kraken and the model: the named idealisation holds on it, nothing changes. |
| `0x0000000055667788` | the behaviour the kernel comment describes: the upper half is cleared. The proved `bsr r32` cells (`BitCount.BsrRR32`, `BitCount.BsrRM32` in `S_bitCount`, `AddrAny.BsrRM32Any` in `S_addrAny`, `BitCount32.BsrRM32Any32` in `S_bitCountAny32`; all in `S_ext`) are then wrong on that CPU for a zero source: Kraken and the model both predict `0x1122334455667788`. Record it as a new issue (stage F's range is I-150..I-159; the next free id at the time) naming the Kraken and model arms (`.bsr` in `Kraken/X64/Semantics.lean`, `x86_bsr` in `vendor/x86isa/Out/Bit.lean`). Fixing it means making the zero-source result vendor-dependent or undefined in both Kraken and the model; until then the cells assume an AMD CPU, as DESIGN §3.8 says. |
| anything else | the destination is undefined in practice on that CPU; the same consequence as the row above. |

The 16- and 64-bit rows are expected unchanged on every vendor (a 16-bit write keeps bits 63:16;
a 64-bit destination has no upper half); a different value there would be a further disagreement
for the 16- and 64-bit `bsr` cells. The `bsf` rows are informational: `bsf` is not a Kraken
operation, but `tzcnt` executes as `bsf` on a CPU without BMI1 (`featuresNeeded`, `Features/`).

**(b), the `sha256*` rows at offsets 1-15:**

| result | meaning |
|---|---|
| `fault signal 11` | the CPU raises #GP as the SDM text and Kraken say. I-130 is then an AMD-only difference: Kraken models Intel; the issue stays open as "Kraken does not describe AMD". |
| `ok same-as-aligned` | the CPU completes, like AMD. Kraken's `checkAlign := true` on the SHA arms then matches no tested hardware: I-130 becomes a Kraken defect against both vendors (Kraken should drop the alignment check on the three SHA arms, or make it nondeterministic). |
| `ok DIFFERS-from-aligned` | the CPU completes but reads other bytes than the operand; a hardware or harness problem to investigate before drawing any conclusion. |

Neither answer to (b) changes a proved theorem: no proved set contains a SHA memory form (`S_D`'s
`ShaRR` is register-register), and where Kraken is stricter than the CPU a Kraken proof never
reaches the faulting branch.

## Intel result (2026-12-11)

`intel-i7-12650h.out`: 12th Gen Intel Core i7-12650H (family 0x6, model 0x9a, stepping 3, Alder Lake), run under WSL2. WSL2 runs user-mode instructions directly on the CPU. The file is the probe's complete output.

* **(a)** Every zero-source `bsr`/`bsf` row, `bsr_32-reg-zero` and `bsr_32-mem-zero` included, leaves the destination at `0x1122334455667788` with ZF = 1, as on AMD. The named idealisation of DESIGN §3.8 holds on this CPU. The upper half is not cleared, contrary to the kernel comment.
* **(b)** All three SHA instructions complete at offset 0 and raise #GP (`fault signal 11`) at offsets 1, 4, 8, 12 and 15, as Kraken and the SDM say. `pshufb-control` faults at 1-15, so the handler works. I-130 is therefore an AMD-only difference: Kraken models Intel.

Caveat: the i7-12650H is a hybrid CPU with P-cores (Golden Cove) and E-cores (Gracemont). The run does not record which core type executed it, and WSL gives no control over that. One Intel microarchitecture is covered for certain; the other probably is but is not shown.
