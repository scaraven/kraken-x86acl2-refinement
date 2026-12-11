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
(`doc/design/EXTEND-3.md`, "Stage T4 as landed"); in round 3 `btc [m], r` stayed outside every
instruction set (`btc_mem_reg_not_extX`, a conjunct of `not_extX_upstream_ops`), and only
`btc [m], imm8` (`0F BA /7`, which accesses the operand word in the model too) was proved, as
batch `S_t4BtcM`. Round 4 stage P2 then proved `btc [m], r` at address size 64 with a register
base (next section); the other `btc [m], r` forms (address size 32, no or `rip` base, 8 bits, a
memory offset) stay outside every instruction set.

## Lean evaluation

`test/hw/t4/issues/run.sh` runs `RunT4.lean` (`#eval` of the executed model and of Kraken) on the
six rows of `test/hw/t4/issues/i110.tsv`; output `test/hw/t4/issues/i110.out`, e.g.

```
btcmr16-heapend-probe	660fbb0f	kraken fails	model completes, rip 0x401004, writes byte 0x7ffe00001fff := 0x0c
```

The model writes the single byte `0x7ffe00001fff` (the last mapped byte) and completes; Kraken's
2-byte load at the same address fails; the CPU faults at 0x7ffe00002000 (`test/hw/t4/run.out`).

## Round 4, stage P2: proved where Kraken has a step

Stage P2 proved `btc [m], r` at address size 64, widths 16, 32 and 64, with a register base
(batch `S_p2BtcMR`, `doc/design/EXTEND-4.md`, "Stage P2 as landed"). The defect is unchanged and
still open against the CPU. It does not reach the refinement:
- Kraken steps only if all `w/8` bytes of the word are in `dmem`.
- Those bytes are canonical and present in the model's memory, and the model's byte is one of
  them (`Sim.P2.btc_byte_addr`, `Sim.P2.btc_byte_range`).
- So the model completes, and `Model.P2.wrN_one_btc` proves that its one-byte store equals
  Kraken's store of the toggled word.

`btc_mem_reg_not_extX` now excludes only a memory offset (`btc [m], [m']`).

New vectors: `test/hw/r4-P2/` (520 cases, AMD EPYC 9254 only).
- All 395 in-range vectors agree, among them words that end on the last mapped byte before an
  unmapped page or start on the first mapped byte after one (`p2edge`), and non-canonical bases
  whose word is canonical and mapped (`p2ncb`).
- In all 125 probes the CPU faults and Kraken fails. 44 of them show this defect: a word that
  straddles into an unmapped page (`p2um`: 4 at W16, 12 at W32, 28 at W64), where the model
  completes. In the other 81 the model also faults.

## Located in ACL2 (2026-12-11)

ACL2 x86isa itself holds the one-byte access, at `7b6e9d0703`. `bit.lisp` calls `rme-size-opt … 1` and `wme-size … 1` on `byte-addr` in the memory arm of all four of `bt`/`bts`/`btr`/`btc` (0F A3/AB/B3/BB).

The SDM allows this: "the processor *may* access 4 bytes … It may do so even when only a single byte needs to be accessed". So this is a fidelity gap, not an SDM violation; the draft says so.

- **ACL2 run:** `issues/acl2-runs/caseC.lsp`, cases C1–C3. A qword `btc`/`bt` at 0x7FFFFFFFFFFF completes, because only the canonical byte is accessed.
- **Silicon:** `drafts/btc_word_access.c` (`.out`). `bt`/`bts`/`btr`/`btc` on the last byte of a page fault on the next page at every operand size tested.
- **Draft:** `drafts/acl2-issue.md`, not posted. Duplicate check on 2026-12-11: no matching issue.

## Posted

2026-12-11 as [acl2/acl2#2126](https://github.com/acl2/acl2/issues/2126). The body as posted is `drafts/posted-body.md`; the ACL2 script in it is `issues/acl2-runs/caseCw.lsp` (cut from `caseC.lsp`), rerun with output `caseCw.out`.
