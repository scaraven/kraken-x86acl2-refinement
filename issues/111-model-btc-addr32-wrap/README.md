# Issue 111 (I-111): the model's `btc [m], r` at address size 32 does not wrap the bit address

Status: CONFIRMED on hardware (round 3, stage T4, 2026-12-10). Cause by reading the Sail
translation (`vendor/x86isa/Out/Bit.lean`); ACL2 x86isa was not read or run for this issue. Not
filed anywhere. No proof depends on it.

## The defect

At address size 32 (`67` prefix), `btc r/m, r` with a memory operand computes
`byte_addr = toInt(addr) + floor(offset / 8)` in `x86_btc_0f_bb` (`vendor/x86isa/Out/Bit.lean`,
line 332) as an unbounded integer and only checks that it is a signed 64-bit value; it does not
reduce the address modulo 2^32. The CPU (and Kraken: `(a.interp + ofInt addrbits wordOff)` at
`addrbits = 32`, then zero-extended) wraps the effective address, offset included, at 2^32.
Where the unwrapped address falls outside the mapped memory and the wrapped one inside it, the
model faults and the CPU completes.

## Evidence

`test/hw/t4/` (`cases.tsv`, `run.out`, `cmp.jsonl.gz`); each case maps the pages named in its
`map=` column:

| case | instruction | start | CPU | Kraken | model |
|---|---|---|---|---|---|
| `btca32-reg-wrapdown-probe` | `addr32 btcl %ecx, (%eax)` | eax = 0x10, ecx = -0x100 (page 0xfffff000 mapped) | completes | completes | faults |
| `btca32-regw-wrapdown-probe` | `addr32 btcw %cx, (%eax)` | eax = 0x10, cx = -0x100 (same) | completes | completes | faults |
| `btca32-reg-wrapup-probe` | `addr32 btcl %ecx, (%eax)` | eax = 0xfffffff0, ecx = 0x80100 (pages 0xfffff000, 0x10000) | completes | completes | faults |

All three are MODEL WRONG ("model faults, hardware does not"). Five further `btca32` probes
(no wrap, register and immediate offsets, upper address bits set) agree.

## Handling

Here Kraken completes, so a simulation proof of `btc [m], r` at address size 32 would be
**false** at these states (the model must make a step and cannot). The form must stay outside
every instruction set until the model wraps the address; stage T4 planned `btc [m], r` only at
address size 64 and did not land it (`doc/design/EXTEND-3.md`, "Stage T4 as landed"); every `btc`
with a memory destination at address size 32 is outside every instruction set
(`btc_mem_aw_not_extX`, a conjunct of `not_extX_upstream_ops`).

## Lean evaluation

`test/hw/t4/issues/run.sh` runs `RunT4.lean` (`#eval` of the executed model and of Kraken) on the
three rows of `test/hw/t4/issues/i111.tsv`; output `test/hw/t4/issues/i111.out`, e.g.

```
btca32-reg-wrapdown-probe	670fbb08	kraken completes	model faults: model step 1 of 1 at rip (some 0x401000): 281474976710640 Out of Memory Range
```

281474976710640 = 0xfffffffffff0: the model's unwrapped address 0x10 − 0x20 (offset −0x100 bits)
in 48 bits; the CPU and Kraken use 0xfffffff0, which is mapped.

## Round 4, stage P2

Stage P2 proved `btc [m], r` at address size 64 only (`doc/design/EXTEND-4.md`, "Stage P2 as
landed"). This issue is unchanged. Address size 32 stays outside every instruction set
(`btc_mem_aw_not_extX`, unchanged).

## Located in ACL2 (2026-12-11)

ACL2 x86isa itself holds the defect, at `7b6e9d0703`. `books/projects/x86isa/machine/instructions/bit.lisp` computes `(byte-addr (+ addr (floor bitOffset-int 8)))` with no reduction to the address size, at lines 174, 294, 427 and 560 (`x86-bt-0F-A3`, `x86-bts-0F-AB`, `x86-btr-0F-B3`, `x86-btc-0F-BB`). So `bt`, `bts` and `btr` share it.

- **ACL2 run:** `issues/acl2-runs/caseC.lsp`, cases D1–D4, output `caseC.out`. ACL2 toggles the bit at 0xFFFFFFFFFFFFFFF0 (D1) and at 0x100010010 (D2), where the CPU uses 0xFFFFFFF0 and 0x10010. In app-view memory nothing faults: ACL2 writes the wrong byte. The Lean model faults instead because its memory is finite.
- **Silicon:** `drafts/btc_addr32_wrap.c` (`.out`) shows the wrap for all four instructions on the AMD EPYC 9254.
- **Draft:** `drafts/acl2-issue.md`, not posted. Duplicate check on 2026-12-11: acl2/acl2 and rems-project/sail-x86-from-acl2 have no matching issue. #2066 (closed) is the bit-number bug, and #1528 does not mention it.

## Posted

2026-12-11 as [acl2/acl2#2125](https://github.com/acl2/acl2/issues/2125). The body as posted is `drafts/posted-body.md`; the ACL2 script in it is `issues/acl2-runs/caseD.lsp` (the D cases of `caseC.lsp`), rerun with output `caseD.out`.
