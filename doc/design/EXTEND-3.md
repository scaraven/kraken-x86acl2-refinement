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
cells have their base+index variant only (the S4 shape). Pass 2 (below) proves the rip-relative,
absolute, index-only and address-size-32 variants.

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
  and every register encoding) and checks its rejects (pass 1: rip-relative, absolute and
  address-size-32 `xchg`, and `mov`; pass 2 admitted those and changed the rejects, below).
- The upstream-operation guard follows the two-append recipe (`xchg_not_upstreamOp` in
  `Ext/UpstreamOps/A.lean`). `upstreamOpB` gains two `false` patterns, one for each proved
  `xchg` form.
- The guard conjunct `∀ d x, ¬ S_extX (.regular aw w (.xchg d x))` became false. Its replacement
  is the narrower true guard `∀ m x, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) → ¬ S_extX
  (.regular aw w (.xchg (.mem m) x))`: `xchg` with a memory operand without a base register, or
  at address size 32, stays out (pass 2 narrowed it again, below). No other existing statement
  changed.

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

**Not done (pass 1).** The memory form at the other operands; done in pass 2 below.

### Pass 2: `xchg [m], r` at every operand

**Scope.** The memory cells at the operands S7 covers (EXTEND-2 "How to extend a memory form to
all modes" and "… to address size 32 with any operand"), counted as S7 counts (cell, mode)
variants:
- address size 64, {rip-relative, base-less (absolute, index-only)}: 4 cells × 2 = 8 new
  variants;
- address size 32, {base register (with or without an index), base-less}: 4 cells × 2 = 8 new
  variants.

16 new (cell, mode) variants; no new cell. Two predicates are appended to `S_xchg` (the batch
itself, `KR/Sim/Forms/Xchg.lean`; no shared set file changed):

| predicate | instruction | file |
|---|---|---|
| `XchgMRAny w` | `xchg [m], r`, address size 64, any `m : AddrExpr` | `KR/Sim/Forms/Xchg/MRAny.lean` |
| `XchgMR32Any w` | `xchg [m], r`, address size 32, `m = ⟨Option.map RegOrRip.reg bo, ix, e⟩` (no `rip`) | `KR/Sim/Forms/Xchg/MR32.lean` |

`S_xchg i := ∃ w, XchgRR w i ∨ XchgMR w i ∨ XchgMRAny w i ∨ XchgMR32Any w i`. `XchgMR w` is
contained in `XchgMRAny w` (take `m` with a base register); it stays so that the set only grows.
Operands the encoder refuses (an `rsp` index; `rip` with an index at address size 64) satisfy the
predicates and are covered only vacuously through `Encodable`, as in S7's `…Any` forms.

**Proofs.** `instrSim_xchgMR` with S7's swaps:
- address size 64: `enc_xchg_mA` (the encoder's bytes for any operand and address size) with
  `enc_gshape`; `mem_decode_any`, the `GShape`/`operand_any` twin of `Rmw.mem_decode` for a form
  without bytes after the displacement (the effective address at `k = 0`, so a rip-relative
  address is relative to the end of the instruction on both sides); Kraken's `xchg_mA_all` at
  `krAddrAny`; the model's `xchg_mem_run` and `sim_storeN_gpr_rip` unchanged;
- address size 32: `enc_gshape32`, `mem_decode_any32` (`operand_any32`, `decode_one32`; the
  prefix vector has `adr = 67`), Kraken's `xchg_mA32_all` at `krAddrAny32` (the 32-bit sum,
  zero-extended), and the model run `xchg_mem_run67` (`KR/Model/Forms/Xchg/Exec32.lean`):
  `xchg_mem_run` with `adr = 67`, under which the handler's `p4?` is `true`; that changes only
  the effective address (`hea` at `p4 = true`), the segment register is the same
  (`select_segment_register_pf67`).

Aliasing is as in pass 1: both sides compute the address once from the registers before the
instruction; at address size 32 the address is the 32-bit sum of the registers' low halves, so a
register operand that is the base or the index is read in full before it is written.

**Classifier and guard.**
- `xchgB` accepts `xchg` with a memory operand at address size 64 (any operand) and at address
  size 32 with a base register or none; `xchgB_sound` covers the new patterns.
- `upstreamOpB`'s `xchg` pattern at address size 64 now takes any operand, and two patterns for
  address size 32 (base register, none) are added.
- The `xchg` conjunct of `not_extX_upstream_ops` became false again (a scratch proof
  `old_xchg_guard_false`, outside the repository, derives `False` from pass 1's conjunct with the
  rip-relative `xchg`). It is replaced by the exact complement of what is proved:
  `∀ m x, (aw = .W8 ∨ aw = .W16 ∨ aw = .W32 ∧ m.base = some .rip) → ¬ S_extX (.regular aw w
  (.xchg (.mem m) x))`. No other conjunct changed.
- `xchg_not_upstreamOp` (`Ext/UpstreamOps/A.lean`) is a four-line proof by cases instead of
  `upstream_guard`, whose case splitting does not reach the `Option.map` base of `XchgMR32Any`.
  Its statement is unchanged.
- `Ext/Xchg.lean`: `xchgAnyProg` (8 instructions: rip-relative, absolute, index-only with scale 1
  and 8 at address size 64; base, base+index, absolute and index-only at address size 32; the
  register as the index in three of them), `xchgAnyProg_classified`. `xchgB_rejects` now lists the
  neighbours that stay out: a `rip` base at address size 32, `xchg` with a memory operand at
  address size 16, and `mov`.

**Witness.** `Ext/XchgAnyWitness.lean` lays out `xchgAnyProg` at 0x401000. The encoder's bytes
(`xchgAnyImage_check`) equal GNU `as` on the AT&T listing (the file's header has the Intel
listing; `as --64 xa.s && objdump -d -M intel xa.o`). Two runs through `headline_ext`:
- `headline_ext_xchgRip_witness`: `xchg [rip + 0x1feff9], rax` at 0x401000 (the address is
  0x401007 + 0x1feff9 = 0x600000) stores `11 × 8` and loads 0x0807060504030201 into rax;
- `headline_ext_xchgA32_witness`: `xchg [ebp*1 + 0x600010], rbp` at address size 32 with rbp =
  0xfffffffffffffff0: the register is the index, and the 32-bit sum 0xfffffff0 + 0x600010 wraps
  to 0x600000. It stores `f0 ff × 7` there and loads 0x0807060504030201 into rbp.

Both are in `test/headline/Axioms.lean`, with a concrete `SailChoice` instance.

**Hardware.** Pass 1's `mode*` vectors (32) already ran these operands. Pass 2 adds `malias*`
(24): the same operands with the register operand the base or the index (`xchg %rcx,
0x10(,%rcx,1)`, `xchg %r13, -0x8(,%r13,8)`, `xchg %rdi, (%edi)` with the upper half of rdi set,
`xchg %r8, -0x4(%esi,%r8d,4)`, `xchg %rsi, -0x4(%esi,%r8d,4)`, `xchg %rbp, 0x600010(,%ebp,1)`,
each at W8-W64). `test/hw/t1/run.sh` on the final tree: "vectors: 1733 of 1733 cases",
`{"agree": 1733}`, `malias*` 24 agree, `mode*` 32 agree. `mutate.out`: store 174 of 174, reg
1,641 of 1,641.

**Defects.** None; no issue opened.

**Files.** `KR/Model/Forms/Xchg/Exec32.lean`, `KR/Sim/Forms/Xchg/{MRAny,MR32}.lean`,
`KR/Ext/XchgAnyWitness.lean`; edits to T1's own `Sim/Forms/Xchg.lean`,
`Sim/Forms/Xchg/{Classify,Sound}.lean` and `Ext/Xchg.lean`; the guard edits above; appends to
`test/headline/Axioms.lean` and the root `KrakenRefinement.lean`; `test/hw/t1/gen.py` (new
family), `cases.tsv`, `run.out`, `cmp.jsonl.gz`, `mutate.out`. Each new file elaborates in about
1 s with `lake env lean`.

**Not done.** Nothing of T1's list. Eip-relative operands have no Kraken encoding (S7).
