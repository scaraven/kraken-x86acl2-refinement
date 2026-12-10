# Extension round 3

Round 3 works through the Not-done table of [EXTEND-2.md](EXTEND-2.md) ("Round 2 summary"). Each
stage has its own "as landed" section below. Cells are counted as EXTEND-ABC §1.7 counts them:
operation × width × operand kind. Addressing-mode and address-size variants of a memory cell are
counted separately.

## Stage T1 as landed (`S_xchg`)

**Scope.** `xchg` is one of the operations upstream Kraken added after the fork (EXTEND-2 stage
S1). Round 2 left all of it out: `xchg r, r` at W8-W64 (4 cells) and `xchg [m], r` (4 cells).
T1 proves all 8 cells. They form one batch, `S_xchg`, appended to `S_A`:

| predicate | instruction | cells |
|---|---|---|
| `XchgRR w` | `xchg d, s`, any two registers of width `w` (`ah`..`bh` included), any address-size tag | `xchg` W8, W16, W32, W64 r,r |
| `XchgMR w` | `xchg [b + ix + e], r`, base register, optional index, address size 64, any register `r` | `xchg` W8, W16, W32, W64 [m],r |

`S_xchg i := ∃ w, XchgRR w i ∨ XchgMR w i` (`KR/Sim/Forms/Xchg.lean`). The predicates take every
width, so the count is 4 widths × 2 operand kinds = 8 cells (`grep -n 'def Xchg\|def S_xchg'
KrakenRefinement/Sim/Forms/Xchg.lean KrakenRefinement/Sim/Forms/Xchg/Kraken.lean`). The memory
cells have their base+index variant only (the S4 shape). The rip-relative, absolute, index-only
and address-size-32 variants are not proved; see "Not done".

**Encodings.** `Enc.xchgOp` (unchanged) emits, for two registers:
- `86`/`87 /r` with `s` in `reg` and `d` in `rm`, or with the fields exchanged under the hint
  `swap`;
- `90+r` at W16-W64 when one operand is the accumulator, unless the hint is `noAcc`. The
  exception is `xchg %eax, %eax`, which is always `87 c0`, because `90` would not clear the upper
  half of `rax`;
- `90` for `xchg %rax, %rax`, and `66 90` for `xchg %ax, %ax`.

For a memory operand the encoder always emits `86`/`87 /r`, never a `lock` prefix.
`enc_xchg_rr` (`KR/Sim/Forms/Xchg/Enc.lean`) splits the register bytes into these four shapes.
`instrSim_xchgRR` proves each shape, so every hint is covered: the default, `swap` and `noAcc`.

**The model.** `x86_xchg` (vendor `Out/Exchange.lean`) behaves as follows
(`KR/Model/Forms/Xchg/Exec.lean`):
- for `90` without REX.B it only advances `rip` (`xchg_nop_run`);
- otherwise it reads the `r/m` operand (or the accumulator), then the `reg` operand (or `r` with
  REX.B). It writes `r/m` first and `reg` second (`xchg_rr_run`, `xchg_acc_run`);
- for memory, it stores at the address it loaded from, then writes the loaded value to the
  register (`xchg_mem_run`).

The dispatcher's only `xchg`-specific fault is `#UD` for a `lock` prefix (`dispatch_xchg`,
`dispatch_xchg_acc` take `_get_prefixes_lck pf = 0`, which the decode lemmas supply). The handler
asks for an alignment check, but alignment checking is off in user mode
(`alignment_checking_enabled_p_run`). So LOCK, the model's path and alignment add no hypothesis.

**Kraken.** `.xchg dst src` reads `dst` (`a`) and `src` (`b`), writes `b` to `dst`, then writes
`a` to `src` (`KR/Sim/Forms/Xchg/Kraken.lean`):
- registers: `xregs m d s = (m.set d (m.get s)).set s (m.get d)` (`xchg_rr_instrEffect`);
- memory: Kraken computes the address once, before either write, loads there, stores `src` at
  the same address, and then writes the loaded value (`xchg_mr_all`).

**Write order.** Kraken writes `d` first and `s` second. The model writes the `r/m` field first.
The two orders differ when the model writes `s` first: under `swap`, and in the `90+r` form when
`s` is the accumulator. `xregs_comm` shows that both orders give the same registers:
- writes to different base registers commute (`set_set_comm`);
- at W16-W64, two registers with the same base are equal (`d = s`), so both writes store the same
  value;
- at W8, a low byte and a high byte of one register (`al`/`ah` and so on) are disjoint bits
  (`set_low_high_comm`, from `mergeHigh8_mergeLow8`).

The `nop` encodings need `xregs_self`: `xchg r, r` at W16 and W64 leaves every register as it
was. `xchg %eax, %eax` is not a `nop`: both sides zero-extend (`87 c0`, `XchgRR` W32).

**Aliasing.** In `xchg [m], r`, `r` may be the base or the index of `[m]`. Both sides compute
the address before writing `r`. The model writes `r` last, after the store. Kraken's store uses
the address `kA` it computed from the old registers. So the load and the store hit the same
bytes on both sides (`instrSim_xchgMR`). The step lemma for "store, then one GPR, then `rip`" is
`sim_storeN_gpr_rip` (`KR/Sim/Forms/Xchg/MR.lean`). The hardware vectors include these aliasing
cases. So does the witness: `xchg [rbx], ebx`.

**Reused libraries.**
- S4: `mem_decode`, `enc_ashape_ix`, `ncorr_enc_all`, `loadW_all`/`storeW_all`, `kA`, `nxt`,
  `rbAcc_wsz`, `MemAgree.loadN`.
- E8: `NCorr` and `rr_decode`. The new `rr_decode_all` is `rr_decode` at every width, with REX.W
  exactly at W64.
- S1: `pre_scan` and `fde_pre_plain_run`, for the no-ModRM `90+r` decode (`acc_decode_x`).
- `sim_gpr2_rip` (pop) and `sim_rip` (cmov) for the register ends.

**Set, classifier, guard.**
- `S_xchg` is appended to `S_A`, and `instrSim_xchg` to `instrSim_A`. These are the only edits to
  `Ext/Set.lean` and `HeadlineExt.lean`, so the set only grows.
- `xchgB` (`Sim/Forms/Xchg/Classify.lean`, imports only Kraken) mirrors `S_xchg`.
  `xchgB_sound` proves it sound.
- `xchg_le_ext` is proved by `ext_embed`, so it does not depend on where the disjunct sits.
- `Ext/Xchg.lean` checks the classifier on one program of 15 instructions (`xchgProg`: every cell
  and every register encoding) and checks its rejects: rip-relative, absolute and address-size-32
  `xchg`, and `mov`.
- The upstream-operation guard follows the two-append recipe (`xchg_not_upstreamOp` in
  `Ext/UpstreamOps/A.lean`). `upstreamOpB` gains two `false` patterns, one for each proved
  `xchg` form.
- The guard conjunct `∀ d x, ¬ S_extX (.regular aw w (.xchg d x))` became false. Its replacement
  is the narrower true guard `∀ m x, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) → ¬ S_extX
  (.regular aw w (.xchg (.mem m) x))`: `xchg` with a memory operand without a base register, or
  at address size 32, stays out. No other existing statement changed.

**Witness.** `Ext/XchgWitness.lean` lays out `xchgProg` at 0x401000. The encoder's bytes
(`xchgImage_check`) are byte-identical to GNU `as` on the Intel-syntax listing in the file's
header:
```
as --64 xchg.s -o xchg.o && objdump -d -M intel xchg.o
```
The same bytes disassemble back to the same instructions. `headline_ext` is applied to two
concrete one-step Kraken runs:
- `headline_ext_xchgHigh_witness`: `xchg ah, al` with rax = 0x…3412 gives rax = 0x…1234;
- `headline_ext_xchgMem_witness`: `xchg [rbx], ebx` with rbx = 0x600000 and `01 02 03 04` at
  0x600000 stores `00 00 60 00` there and gives rbx = 0x04030201.

Both are in `test/headline/Axioms.lean`, with a concrete `SailChoice` instance.

**Hardware.** `test/hw/t1/` was run on the CPU before the proofs:
- `gen.py` writes `cases.tsv`; `run.sh WORKDIR [SHARDS] > run.out` also writes `cmp.jsonl.gz`
  and `mutate.out`; `summary.py` tabulates the results.
- 1,709 vectors, all agree (CPU = Kraken = the model): `run.out`, "vectors: 1709 of 1709 cases",
  `{"agree": 1709}`. By family:
  - `rr8` 338: every ordered pair of `al cl dl bl ah ch dh bh bpl sil dil r8b r9b r12b r15b`
    except a high byte against a register that needs REX (no encoding); default and `swap`;
  - `rr16`/`rr32`/`rr64` 383 each: the 15 × 15 ordered pairs without `rsp` (default hint),
    `swap` for every accumulator pair and the pairs of 10 other registers, `noAcc` for every
    accumulator pair. This covers `90+r`, `66 90`, `90` and `87 c0`;
  - `rrsp*` 72: `rsp` (`spl` at W8) against `rax`, `rcx` and `r9` at each width, both orders,
    all three hints;
  - `mem*` 100: four memory shapes at each width, both operand orders;
  - `alias*` 18: the register is the base or the index, including `xchg %rsp, (%rsp)`,
    `xchg %ah, 8(%rax)`, `xchg %rcx, 0x10(%rdx,%rcx,1)`;
  - `mode*` 32: rip-relative, absolute, index-only and address-size-32 operands. These agree, but
    those variants are not proved.
- Self-test (`mutate.out`): a stored byte flipped in the model's result is caught in 150 of 150
  vectors with a store. Bit 8 of a register the model wrote is flipped and caught in 1,617 of
  1,617 vectors. In the other 92 the exchange changes no register: a W8, W16 or W64 register
  with itself, or a low and a high byte that hold the same value. `hw.py` gained the `reg`
  mutation for this.

**Defects.** None. The hardware, the model and Kraken agree on every vector, including the
aliasing and high-byte cases. No issue was opened (I-80 and up are unused).

**CPU features.** None new. `xchg` is base x86-64.

**G-enc.** The encoder did not change, so G-enc gains no rows. S1 already has `xchg` rows in
`test/genc/s1/Rows.lean`, default hint. The witness program is checked against GNU `as` as above.

**Files.**
- `KR/Model/Forms/Xchg/Exec.lean`;
- `KR/Sim/Forms/Xchg/{Kraken,Enc,RR,MR,Classify,Sound}.lean` and `KR/Sim/Forms/Xchg.lean`;
- `KR/Ext/Xchg.lean`, `KR/Ext/XchgWitness.lean`;
- appends to `KR/Ext/Set.lean`, `KR/HeadlineExt.lean`, `KR/Ext/UpstreamOps/A.lean`,
  `test/headline/Axioms.lean` and the root `KrakenRefinement.lean`;
- edits to `upstreamOpB` (`KR/Ext/UpstreamOps/Guard.lean`) and `not_extX_upstream_ops`
  (`KR/Ext/UpstreamOps.lean`), as described above;
- `test/hw/t1/`, and the `reg` mutation in `test/hw/hw.py`.

Each new file elaborates in under 3 s on its own (`lake env lean`). `Ext/UpstreamOps/A.lean`
takes 7.8 s in `lake build`.

**Not done.**

| item | cells / variants | blocker | estimate |
|---|---|---|---|
| `xchg [m], r` at rip-relative, absolute and index-only operands, address size 64 | 4 cells × 3 modes = 12 variants | not started. S7's recipe applies: restate `XchgMR` over `enc_gshape`/`operand_any`, then reuse `xchg_mem_run` unchanged. Hardware already agrees (`mode*` vectors) | about half a day |
| `xchg [m], r` at address size 32 | 4 cells, base(+index) and base-less | not started. S7's `enc_gshape32`/`operand_any32` recipe; hardware agrees (`a32*` vectors) | about half a day |

The upstream guard keeps these variants out of every set.
