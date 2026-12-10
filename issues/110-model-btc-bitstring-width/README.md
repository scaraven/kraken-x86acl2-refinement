# Issue 110 (I-110): the model's `btc [m], r` accesses one byte, the CPU the whole operand

Status: CONFIRMED on hardware (round 3, stage T4, 2026-12-10; the host of `test/hw/`). Cause by
reading the Sail translation (`vendor/x86isa/Out/Bit.lean`); ACL2 x86isa itself was not read or
run for this issue, so whether ACL2 or the translation holds the defect is not settled. Not filed
anywhere. No proof depends on it (see "Handling").

## The defect

`btc r/m, r` with a memory operand (`0F BB /r`, bit-string addressing) in
`x86_btc_0f_bb` (`vendor/x86isa/Out/Bit.lean:285`; the read at line 336, the write at line 367) reads and writes
**one byte**: it computes `byte_addr = addr + floor(offset / 8)` and the bit `offset mod 8`, and
calls `rme_size … 1` / `wme_size … 1`. The CPU (and Kraken, `Semantics.lean` `.btc`, memory
destination with a register offset: `effAddr = addr + floor(offset / w) * (w / 8)`, a `w`-bit
load and store) accesses the **operand-size word** that contains the bit. The bit that changes
and CF are the same on both sides; the difference is which bytes are accessed. A word that
straddles into an unmapped page therefore faults on the CPU and in Kraken but not in the model.

## Evidence

`test/hw/t4/` (`cases.tsv`, `run.out`, `cmp.jsonl.gz`), six probe vectors (heap mapped at
0x7ffe00001000, 0x1000 bytes, nothing below or above):

| case | instruction | start | CPU | Kraken | model |
|---|---|---|---|---|---|
| `btcmr16-heapend-probe` | `btcw %cx, (%rdi)` | rdi = 0x7ffe00001fff, rcx = 0 | #PF at 0x7ffe00002000 | fails | completes |
| `btcmr32-heapend-probe` | `btcl %ecx, (%rdi)` | same | #PF at 0x7ffe00002000 | fails | completes |
| `btcmr64-heapend-probe` | `btcq %rcx, (%rdi)` | same | #PF at 0x7ffe00002000 | fails | completes |
| `btcmr16-heapstart-probe` | `btcw %cx, (%rdi)` | rdi = 0x7ffe00001001, rcx = -1 | #PF at 0x7ffe00000fff | fails | completes |
| `btcmr32-heapstart-probe` | `btcl %ecx, (%rdi)` | same, ecx = -1 | #PF at 0x7ffe00000ffd | fails | completes |
| `btcmr64-heapstart-probe` | `btcq %rcx, (%rdi)` | same, rcx = -1 | #PF at 0x7ffe00000ff9 | fails | completes |

All six are classed MODEL WRONG ("hardware faults, model does not"). The 98 in-range `btcmr*`
vectors (offsets up to ±2^34 bits, an index with scale 2) agree, as do the 6 further probes whose
address is non-canonical or unmapped on every side.

## Handling

The six cases fault in Kraken (`nonmem_load` / `nonmem_store`), so Kraken's step there is
`False` and a simulation proof would hold vacuously at them; the model is *more* permissive, not
less. A proof of `btc [m], r` would still have to relate a one-byte model store to Kraken's
`w`-byte store of the toggled word (the other bytes unchanged). Stage T4 did not land that proof
(`doc/design/EXTEND-3.md`, "Stage T4 as landed"); `btc [m], r` stays outside every instruction set
(`btc_mem_reg_not_extX`, a conjunct of `not_extX_upstream_ops`). Only `btc [m], imm8` (`0F BA /7`,
which accesses the operand word in the model too) is proved, as batch `S_t4BtcM`.

## Lean evaluation

`test/hw/t4/issues/run.sh` runs `RunT4.lean` (`#eval` of the executed model and of Kraken) on the
six rows of `test/hw/t4/issues/i110.tsv`; output `test/hw/t4/issues/i110.out`, e.g.

```
btcmr16-heapend-probe	660fbb0f	kraken fails	model completes, rip 0x401004, writes byte 0x7ffe00001fff := 0x0c
```

The model writes the single byte `0x7ffe00001fff` (the last mapped byte) and completes; Kraken's
2-byte load at the same address fails; the CPU faults at 0x7ffe00002000 (`test/hw/t4/run.out`).
