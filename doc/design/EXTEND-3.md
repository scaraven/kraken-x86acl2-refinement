# Extension round 3

Round 3 works through the Not-done table of [EXTEND-2.md](EXTEND-2.md) ("Round 2 summary"). Each
stage has its own "as landed" section below. Cells are counted as EXTEND-ABC §1.7 counts them:
operation × width × operand kind. Addressing-mode and address-size variants of a memory cell are
counted separately.

## Stage T1 as landed (`S_xchg`)

This section states the final state of T1 (after both passes and the review close-out). The pass
history is in the last paragraph.

**Scope.** `xchg` is one of the operations upstream Kraken added after the fork (EXTEND-2 stage
S1). Round 2 left all of it out: `xchg r, r` at W8-W64 (4 cells) and `xchg [m], r` at W8-W64
(4 cells). T1 proves all 8 cells, and the memory cells at every operand S7 covers. They form one
batch, `S_xchg`, appended to `S_A`:

| predicate | instruction | file |
|---|---|---|
| `XchgRR w` | `xchg d, s`, any two registers of width `w` (`ah`..`bh` included), any address-size tag | `KR/Sim/Forms/Xchg/Kraken.lean` |
| `XchgMR w` | `xchg [b + ix + e], r`, base register, optional index, address size 64 | `KR/Sim/Forms/Xchg/Kraken.lean` |
| `XchgMRAny w` | `xchg [m], r`, address size 64, any `m : AddrExpr` | `KR/Sim/Forms/Xchg/MRAny.lean` |
| `XchgMR32Any w` | `xchg [m], r`, address size 32, `m = ⟨Option.map RegOrRip.reg bo, ix, e⟩` (base register or none, no `rip`) | `KR/Sim/Forms/Xchg/MR32.lean` |

`S_xchg i := ∃ w, XchgRR w i ∨ XchgMR w i ∨ XchgMRAny w i ∨ XchgMR32Any w i`
(`KR/Sim/Forms/Xchg.lean`). `XchgMR w` is contained in `XchgMRAny w`; it stays so that the set
only grows. Operands the encoder refuses (an `rsp` index; `rip` with an index; `ah` with a REX
register) satisfy the predicates and are covered only vacuously through `Encodable`, as in E8's
`NarrowRR` and S7's `…Any` forms.

**Count.** Every predicate takes every width, so the cells are 4 widths × 2 operand kinds = 8
(`grep -n 'def Xchg\|def S_xchg' KrakenRefinement/Sim/Forms/Xchg.lean
KrakenRefinement/Sim/Forms/Xchg/*.lean`). The memory cells, counted in (cell, mode) variants as S7
counts them: address size 64 {base register (S4's shape), rip-relative, base-less (absolute,
index-only)} and address size 32 {base register (with or without an index), base-less}: 4 cells ×
5 = 20 variants. Pass 1 proved the 4 base-register variants at address size 64; pass 2 the other
16.

**Encodings.** `Enc.xchgOp` (unchanged) emits, for two registers:
- `86`/`87 /r` with `s` in `reg` and `d` in `rm`, or with the fields exchanged under the hint
  `swap`;
- `90+r` at W16-W64 when one operand is the accumulator, unless the hint is `noAcc`. The
  exception is `xchg %eax, %eax`, which is always `87 c0`, because `90` would not clear the upper
  half of `rax`;
- `90` for `xchg %rax, %rax`, and `66 90` for `xchg %ax, %ax`.

For a memory operand the encoder always emits `86`/`87 /r` (with `67` at address size 32), never a
`lock` prefix. `enc_xchg_rr` (`KR/Sim/Forms/Xchg/Enc.lean`) splits the register bytes into these
four shapes, and `instrSim_xchgRR` proves each shape, so every hint is covered: the default,
`swap`, `noAcc`, and both. `enc_xchg_mA` (`MRAny.lean`) gives the memory bytes for any operand and
address size.

**The model.** `x86_xchg` (vendor `Out/Exchange.lean`) behaves as follows
(`KR/Model/Forms/Xchg/Exec.lean`, `Exec32.lean`):
- for `90` without REX.B it only advances `rip` (`xchg_nop_run`);
- otherwise it reads the `r/m` operand (or the accumulator), then the `reg` operand (or `r` with
  REX.B). It writes `r/m` first and `reg` second (`xchg_rr_run`, `xchg_acc_run`);
- for memory, it stores at the address it loaded from, then writes the loaded value to the
  register (`xchg_mem_run`; `xchg_mem_run67` at address size 32, where the handler's `p4?` is
  `true`: that changes only the effective address, and the segment register is the same,
  `select_segment_register_pf67`).

The dispatcher's only `xchg`-specific fault is `#UD` for a `lock` prefix (`dispatch_xchg`,
`dispatch_xchg_acc` take `_get_prefixes_lck pf = 0`, which the decode lemmas supply). The handler
asks for an alignment check, but alignment checking is off in user mode
(`alignment_checking_enabled_p_run`). So LOCK, the model's path and alignment add no hypothesis.

**Kraken.** `.xchg dst src` reads `dst` (`a`) and `src` (`b`), writes `b` to `dst`, then writes
`a` to `src` (`KR/Sim/Forms/Xchg/Kraken.lean`):
- registers: `xregs m d s = (m.set d (m.get s)).set s (m.get d)` (`xchg_rr_instrEffect`);
- memory: Kraken computes the address once, before either write, loads there, stores `src` at
  the same address, and then writes the loaded value (`xchg_mr_all`; `xchg_mA_all` at
  `krAddrAny`, `xchg_mA32_all` at `krAddrAny32`, the 32-bit sum zero-extended).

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
the address once, from the registers before the instruction (at address size 32, the 32-bit sum
of their low halves). The model writes `r` last, after the store; Kraken's store uses the address
it computed from the old registers. So the load and the store hit the same bytes on both sides.
The step lemma for "store, then one GPR, then `rip`" is `sim_storeN_gpr_rip`
(`KR/Sim/Forms/Xchg/MR.lean`). A rip-relative address is relative to the end of the instruction on
both sides (`mem_decode_any` takes the effective address at `k = 0`: no bytes follow the
displacement).

**Proofs and reused libraries.**
- `instrSim_xchgRR` (`RR.lean`), `instrSim_xchgMR` (`MR.lean`), `instrSim_xchgMRAny`
  (`MRAny.lean`), `instrSim_xchgMR32Any` (`MR32.lean`); none has a hypothesis beyond
  `InstrSimFor Enc.enc`.
- S4: `mem_decode`, `enc_ashape_ix`, `ncorr_enc_all`, `loadW_all`/`storeW_all`, `kA`, `nxt`,
  `rbAcc_wsz`, `MemAgree.loadN`. S7: `enc_gshape`/`enc_gshape32`, `operand_any`/`operand_any32`,
  `gshape_split`, `decode_one`/`decode_one32`, from which `mem_decode_any`/`mem_decode_any32`.
- E8: `NCorr` and `rr_decode`. The new `rr_decode_all` is `rr_decode` at every width, with REX.W
  exactly at W64.
- S1: `pre_scan` and `fde_pre_plain_run`, for the no-ModRM `90+r` decode (`acc_decode_x`).
- `sim_gpr2_rip` (pop) and `sim_rip` (cmov) for the register ends.

**Set, classifier, guard.**
- `S_xchg` is appended to `S_A`, and `instrSim_xchg` to `instrSim_A`. These are the only edits to
  `Ext/Set.lean` and `HeadlineExt.lean`, so the set only grows.
- `xchgB` (`Sim/Forms/Xchg/Classify.lean`, imports only Kraken) mirrors `S_xchg`: `xchg` with two
  registers, with any memory operand at address size 64, or at address size 32 with a base
  register or none. `xchgB_sound` proves it sound. `xchg_le_ext` is proved by `ext_embed`, so it
  does not depend on where the disjunct sits.
- `Ext/Xchg.lean` checks the classifier on `xchgProg` (15 instructions: every cell and every
  register encoding) and `xchgAnyProg` (8 instructions: rip-relative, absolute, index-only with
  scale 1 and 8 at address size 64; base, base+index, absolute and index-only at address size 32;
  the register as the index in three of them). `xchgB_rejects` lists the neighbours that stay out:
  a `rip` base at address size 32, `xchg` with a memory operand at address size 16 (with base and
  without), and `mov`.
- `upstreamOpB` (`Ext/UpstreamOps/Guard.lean`) is `false` on four `xchg` patterns: two registers
  at any address size; memory at address size 64; memory at address size 32 with no base; with a
  base register. `xchg_not_upstreamOp` (`Ext/UpstreamOps/A.lean`, appended with its name in the
  `upstream_cases` list) is a four-line proof by cases instead of `upstream_guard`, whose case
  splitting does not reach the `Option.map` base of `XchgMR32Any`.
- The guard conjunct `∀ d x, ¬ S_extX (.regular aw w (.xchg d x))` of `not_extX_upstream_ops`
  became false. Its replacement is the exact complement of what is proved:
  `∀ m x, (aw = .W8 ∨ aw = .W16 ∨ aw = .W32 ∧ m.base = some .rip) → ¬ S_extX (.regular aw w
  (.xchg (.mem m) x))`. No other existing statement changed.

**Witnesses.** Both programs are laid out at 0x401000, and the encoder's bytes
(`xchgImage_check`, `xchgAnyImage_check`, kernel) are byte-identical to GNU `as` on the listings
in the files' headers (`as --64 xchg.s -o xchg.o && objdump -d -M intel xchg.o`); the bytes
disassemble back to the same instructions. `headline_ext` is applied to four concrete one-step
Kraken runs:
- `headline_ext_xchgHigh_witness` (`Ext/XchgWitness.lean`): `xchg ah, al` with rax = 0x…3412
  gives rax = 0x…1234;
- `headline_ext_xchgMem_witness`: `xchg [rbx], ebx` with rbx = 0x600000 and `01 02 03 04` at
  0x600000 stores `00 00 60 00` there and gives rbx = 0x04030201;
- `headline_ext_xchgRip_witness` (`Ext/XchgAnyWitness.lean`): `xchg [rip + 0x1feff9], rax` at
  0x401000 (the address is 0x401007 + 0x1feff9 = 0x600000) stores `11 × 8` and loads
  0x0807060504030201 into rax;
- `headline_ext_xchgA32_witness`: `xchg [ebp*1 + 0x600010], rbp` at address size 32 with rbp =
  0xfffffffffffffff0: the register is the index, and the 32-bit sum 0xfffffff0 + 0x600010 wraps
  to 0x600000. It stores `f0 ff × 7` there and loads 0x0807060504030201 into rbp.

All four, the image checks and `progIn_ext_of_xchg` are in `test/headline/Axioms.lean`, the
witnesses with a concrete `SailChoice` instance.

**Hardware.** `test/hw/t1/`: `gen.py` writes `cases.tsv`; `run.sh WORKDIR [SHARDS] > run.out`
also writes `cmp.jsonl.gz` and `mutate.out`; `summary.py` tabulates the results. 1,877 vectors,
all agree (CPU = Kraken = the model): `run.out`, "vectors: 1877 of 1877 cases",
`{"agree": 1877}`. By family:
- `rr8` 338: every ordered pair of `al cl dl bl ah ch dh bh bpl sil dil r8b r9b r12b r15b`
  except a high byte against a register that needs REX (no encoding); default and `swap`;
- `rr16`/`rr32`/`rr64` 383 each: the 15 × 15 ordered pairs without `rsp` (default hint),
  `swap` for every accumulator pair and the pairs of 10 other registers, `noAcc` for every
  accumulator pair. This covers `90+r`, `66 90`, `90` and `87 c0`;
- `both16`/`both32`/`both64` 29 each: `swap` and `noAcc` together on every pair with the
  accumulator;
- `rrsp*` 72: `rsp` (`spl` at W8) against `rax`, `rcx` and `r9` at each width, both orders,
  all three hints;
- `mem*` 100: four memory shapes at each width, both operand orders;
- `alias*` 18: the register is the base or the index, including `xchg %rsp, (%rsp)`,
  `xchg %ah, 8(%rax)`, `xchg %rcx, 0x10(%rdx,%rcx,1)`;
- `mode*` 32: rip-relative, absolute, index-only and address-size-32 operands;
- `malias*` 24: those operands with the register the base or the index (`xchg %rcx,
  0x10(,%rcx,1)`, `xchg %r13, -0x8(,%r13,8)`, `xchg %rdi, (%edi)` with the upper half of rdi set,
  `xchg %r8, -0x4(%esi,%r8d,4)`, `xchg %rsi, -0x4(%esi,%r8d,4)`, `xchg %rbp, 0x600010(,%ebp,1)`,
  each at W8-W64);
- `flags` 57: one vector per encoding shape (`86`/`87 /r`, `swap`, both hints, `90+r`, `90`,
  `66 90`, `87 c0`, memory, rip-relative, address size 32) started with CF ZF SF OF = 1111, 1010
  and 0101. Every other family starts with these four clear, so this family is what shows that
  `xchg` keeps set flags.

Order: the `rr*`, `rrsp*`, `mem*`, `alias*` and `mode*` families (1,709 vectors) ran on the CPU
before the proofs. `malias*` (24) ran after the pass-2 proofs, and `flags` and `both*` (144) were
added in the review close-out; all agree.

Self-test (`mutate.out`, `hw.py compare --mutate`): a stored byte flipped in the model's result is
caught in 192 of 192 vectors with a store; bit 8 of a register the model wrote is flipped and
caught in 1,777 of 1,777 vectors (in the other 100 the exchange changes no register: a W8, W16 or
W64 register with itself, or a low and a high byte that hold the same value); a flag flipped is
caught in 1,877 of 1,877. `hw.py` gained the `reg` mutation for this.

**Defects.** None. The hardware, the model and Kraken agree on every vector, including the
aliasing, high-byte and set-flag cases. No issue was opened (I-80 and up are unused).

**CPU features.** None new. `xchg` is base x86-64.

**G-enc.** The encoder did not change, so G-enc gains no rows. S1 already has `xchg` rows in
`test/genc/s1/Rows.lean`, default hint. The witness programs are checked against GNU `as` as above.

**Files.**
- `KR/Model/Forms/Xchg/{Exec,Exec32}.lean`;
- `KR/Sim/Forms/Xchg/{Kraken,Enc,RR,MR,MRAny,MR32,Classify,Sound}.lean` and
  `KR/Sim/Forms/Xchg.lean`;
- `KR/Ext/Xchg.lean`, `KR/Ext/XchgWitness.lean`, `KR/Ext/XchgAnyWitness.lean`;
- appends to `KR/Ext/Set.lean`, `KR/HeadlineExt.lean`, `KR/Ext/UpstreamOps/A.lean`,
  `test/headline/Axioms.lean` and the root `KrakenRefinement.lean`;
- edits to `upstreamOpB` (`KR/Ext/UpstreamOps/Guard.lean`), `not_extX_upstream_ops`
  (`KR/Ext/UpstreamOps.lean`) and docstrings of the guard files, as described above;
- `test/hw/t1/`, and the `reg` mutation in `test/hw/hw.py`.

Each new file elaborates in under 3 s on its own (`lake env lean`). `Ext/UpstreamOps/A.lean`, the
whole group-A guard, takes 7.2 s with `lake env lean` and 8.1 s in `lake build` (close-out
measurement, shared host).

**History.** Pass 1 proved `XchgRR` and `XchgMR` (the base-register variant at address size 64),
with the guard conjunct `∀ m x, (aw ≠ .W64 ∨ ∀ b, m.base ≠ some (.reg b)) → …` and two `upstreamOpB`
patterns; it rejected the rip-relative, absolute and address-size-32 operands. Pass 2 appended
`XchgMRAny` and `XchgMR32Any` to `S_xchg` (T1's own file; no shared set file changed), narrowed
the conjunct again to the one above (a scratch proof outside the repository, `old_xchg_guard_false`,
derives `False` from pass 1's conjunct with a rip-relative `xchg`) and restated `xchgB_rejects`.
The review close-out added the `flags` and `both*` vectors and the flag self-test.

**Not done.** Nothing of T1's list. Eip-relative operands have no Kraken encoding (S7).
