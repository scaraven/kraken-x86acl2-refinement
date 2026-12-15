# Issue 300 (I-300): Kraken completes a 512-bit store at address size 32 that crosses 2^32; this AMD CPU faults

Status: CONFIRMED on hardware (AMD EPYC 9254, Zen 4), with Kraken executed on the same inputs.
Found in sweep K (`test/hw/sweep-k/`). Filed as AeneasVerif/kraken#370 (2026-12-15; text as posted in `ISSUE-DRAFT.md`). A read-only search of
AeneasVerif/kraken issues for "addr32", "address size", "4 GiB", "wrap", "AVX-512 store" and "zmm"
found no duplicate.

Class: **KRAKEN SOUNDNESS on this CPU**. It is implementation-specific and probably AMD-only;
see "Vendor" below.

## The disagreement

Take a 64-byte EVEX store (`vmovdqu32 zmm, m512` or `vmovups zmm, m512`) with the address-size
prefix `67`. When its 32-bit effective address EA lies in `[2^32-32, 2^32)`, the store's second
32-byte half starts at or above 2^32:

* **Kraken** zero-extends EA to 64 bits and writes the 64 bytes `[EA, EA+64)` linearly. It
  completes and writes the bytes at `0x100000000` and above.
  * The access goes through `MachineData.setAvx` → `MachineData.storeAvx` → `require_access` in
    `.lake/packages/Kraken/Kraken/X64/Semantics.lean`, around lines 392, 455 and 515.
  * `require_access` splits an access only where it wraps at 2^64.
  * `AddrExpr.interp` (line 475) applies `BitVec.ofInt aw` only to EA itself, not to EA plus each
    byte offset.
* **Zen 4** computes the upper 32-byte half at `(EA + 32) mod 2^32`. It raises #PF at
  `si_addr = EA + 32 - 2^32`, which is in page 0, and that page is never mapped (Linux
  `vm.mmap_min_addr = 65536`). With EA = 2^32 - k, the fault address is `32 - k`.

The following accesses straddle 2^32 linearly without a fault, as Kraken says:

* the same store when the *upper* half starts below 2^32 and straddles it (k = 33..63);
* the 512-bit *load*;
* every 256-bit and 128-bit EVEX/VEX load and store;
* GPR `movq` loads and stores.

## Vectors

The sweep found 23 vectors: `vmovdqu32` and `vmovups` at width 512, operand kind `.mr`, `.a32`, in
both register banks (zmm0-15 and zmm16-31). All are in the memory class `w4g`, which means the EA
lies within 64 bytes below 2^32. Each one is `SOUND-fault`: Kraken `ok`, CPU `fault 11`. For
example (from `test/hw/sweep-k/cmp.jsonl.gz`):

| name | bytes (encoder `Enc.encodeAtX`) | EA | CPU si_addr |
|---|---|---|---|
| `vmovdqu32.W512.mr.a32.lo#4` | `67 62 f1 7e 48 7f 34 25 ee ff ff ff` (`vmovdqu32 %zmm6, 0xffffffee` addr32) | 0xffffffee | 0xe |
| `vmovdqu32.W512.mr.a32.lo#7` | `67 62 f1 7e 48 7f 3c 25 e1 ff ff ff` | 0xffffffe1 | 0x1 |

In both rows Kraken's memory diff lists bytes `0xffffffee..0x10000002d` and `0xffffffe1..0x100000020`.
These shapes have 131 vectors in class `w4g`. The other 108 agree: Kraken and the CPU both complete
with the same result, because their EA is below `2^32-32`. A script checked all 23 `SOUND-fault`
rows: Kraken's lowest written address is in `[2^32-32, 2^32)` in every one, and in every one the
CPU's `si_addr` equals that address `+ 32 - 2^32`.

## Reproducer (native, no ptrace)

`a32wrap.c` in this directory. Build and run it with
`gcc -O1 -mavx512f -o a32wrap a32wrap.c && ./a32wrap`. It maps `0xfffff000..0x100001000` and runs
each access at EA = 2^32 - k for k = 1..size. Output on the EPYC 9254 (`a32wrap.out`, shortened
here):

```
vmovdqu32 zmm store        k=1:fault@0x1f k=2:fault@0x1e ... k=31:fault@0x1 k=32:fault@0
vmovdqu32 zmm load         all ok (no wrap)
vmovups zmm store          k=1:fault@0x1f ... k=32:fault@0
vmovdqu32 ymm store        all ok (no wrap)
vmovdqu32 ymm load         all ok (no wrap)
vmovdqu ymm store (VEX)    all ok (no wrap)
vmovdqu32 xmm store        all ok (no wrap)
movq store                 all ok (no wrap)
movq load                  all ok (no wrap)
```

## SDM

The following is a paraphrase, not a quotation. In 64-bit mode, the address-size prefix selects a
32-bit effective address, which is zero-extended to 64 bits to form the linear address. This is
Intel SDM Vol. 1, §3.3.7 "Address Calculations in 64-Bit Mode", and Vol. 2, §2.2.1. No SDM text
we know of says what happens when the bytes of a single access run past 2^32 under a 32-bit
address size. Kraken assumes linear continuation. Zen 4 does linear continuation within each
32-byte half but wraps the start address of the second half.

## Vendor

Zen 4 implements AVX-512 as two 256-bit operations. The wrap pattern matches that: the
upper-half address is computed in the 32-bit address space. Intel CPUs with native 512-bit
datapaths may well behave as Kraken assumes. This was **not verified**: the only Intel machine
used by this project, the i7-12650H in `test/hw/intel-probe/`, has no AVX-512. To check, run
`a32wrap.c` on an AVX-512 Intel CPU.

## Effect

A Kraken proof about a program that does such a store would describe a successful step with
memory at 2^32 and above written. On Zen 4 the program faults instead, or, if page 0 were mapped,
writes the upper 32 bytes at address 0..31. The case is narrow: address-size override, an EVEX
512-bit store, and an EA in the last 32 bytes below 4 GiB.

## Suggested fix (Kraken is read-only here; this is only a note)

Any one of these would do:

* In `storeAvx`, or wherever the address is formed for aw32 accesses, refuse an access whose bytes
  cross 2^32 by returning `unimplemented`. That matches the existing policy for unmodelled corners.
* Or model it as two halves: compute each 32-byte half of a 512-bit store at
  `(EA + 32·i) mod 2^aw`. That is Zen 4 behaviour, but it would make Kraken AMD-specific.
* Or add a precondition to the step relation that aw32 accesses do not cross 2^32.
