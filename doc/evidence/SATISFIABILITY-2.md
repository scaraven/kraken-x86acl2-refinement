# SATISFIABILITY-2: the round-1 relation, as written, on the target stack

Answers review findings E-1 and F-3: the evidence in SATISFIABILITY.md was for the round-0
relation (per-bit mode clause, CPL 0, Smoke.lean's state, no Frame or SameDom), on upstream
Kraken and the v4.29 model. This run checks the relation of DESIGN.md §2–§3 as now written, on
the kevaundray fork 6930e39c and the vendored v4.36 model inside kraken-refinement.

Harness: `kraken-refinement/satisfiability/` (`Lockstep.lean`, `run2.py`, `postcheck2.py`,
`summarize2.py`, `extract_fns.py`; README "Round 2"). Saved results: `satisfiability/results/`
(`summary2.json`, `postcheck2.json`, `run2.log`, `fault-injection2.json`, `i1-and-c10.json`).
Full artefacts (traces, per-run states, encodings): `<run>/sat2-work/final/` (main run), `final-fi/` (mutations), `full/` (an identical earlier run).
Nothing was committed.

## 1. Setup (what was run)

- **One process, one toolchain.** Kraken fork and model are both in kraken-refinement on
  v4.36.0, so the two-driver JSON exchange is gone. `Lockstep.lean` is run with
  `lake env lean --run` from the package root. It imports `Out.Main` rather than `Out`, because
  `Out` declares a top-level `main`. Why one process: states never leave Lean, so nothing is
  serialised or deserialised, and the Kraken state, σ and the checker are values in the same
  program. Startup takes under 1 s. With every clause checked at every step, a step costs 20–100 ms
  (interpreted; slower under load). Python still drives GNU as/ld and the parallel runs.
- **Fork differences handled.**
  - Kraken's step is `step1` under `Host`. The harness builds `layout.apply prog` from the
    assembled sizes (this is `Host.exe`) and `Executable.labels exe gotSlot` (this is Host's
    `Labels` instance). It evaluates `Executable.step exe s .done labels`.
    `example [Host] : step1 Host.exe s P = (Executable.step Host.exe s .done (Executable.labels Host.exe Host.gotSlot)).All P := rfl`
    elaborates in `Lockstep.lean`.
  - Labels are total: the fork has no `resolve_label` effect, and an unknown label is −1.
  - `gotSlot`: slot i of a program's GOT list is at 0x600000 + 8i, and dmem holds the callee's
    label address there.
  - `addr_determines_offset` holds because the image is shorter than 2^64; `addrOf` is checked
    against the assembled prefix sums.
  - The fork lacks `Memcpy.lean`, `CallConv/*` and `p2_jump`, so their program text is copied
    verbatim from upstream. The other Examples.lean programs have the same text in the fork
    (checked with diff), apart from one comment in p3. They are private to their module, so they are
    copied too.
- **Encoding.** As in round 1: Kraken's own AT&T printer and GNU as, with sizes read from
  marker labels. New: `sym@GOTPCREL` is printed as `__got_sym`, an absolute symbol given by
  `ld --defsym`. That gives the same disp32 (`gotSlot sym − next`) with no GOTPCRELX relaxation.
  The object may contain only PC32 relocations against `__got_*`, and this is asserted.
- **userInit, literally (DESIGN §3.3).**
  - Booleans: app_view = true; the other eight Booleans false.
  - ctrs[0] = 0x8005_0033, ctrs[4] = 0x620, other ctrs 0.
  - msrs[0] = 0xD01, other msrs 0.
  - seg_visibles = 0, 0x33, 0x2B, 0, 0, 0.
  - seg_hidden_attrs[1] = 0x2FA, built with the generated `_update_code_segment_descriptor_attributesbits_{l,d,p,dpl,s,msb_of_type,r}`.
  - Other segment vectors, strs, ssr_* and haltAddrReg are 0; rflags = 0x202.
  - `sail_model_init` is not called, so userInit does not depend on the choice source.
  - σ₀ = userInit plus the R-named values (R_total's construction).
  - At σ₀ under all three sources: `n64_bit_modep = true`, CPL = 3,
    `alignment_checking_enabled_p = false`.
- **The checker** (decidable; every violated clause is named):
  - `R.regs`, `R.zmms`, `R.flags` (bits 0,2,4,6,7,11 and DF = bit 10).
  - `R.pc`: rip = pc, and `Canonical` computed as `(a.setWidth 48).signExtend 64 = a`.
  - `R.dmem`: canonical address, and the byte at `memKey`.
  - `R.code` and `R.disj`.
  - `UserMode64`:
    - all 40 registers are present (an exhaustive `match` keeps the list complete);
    - every `Pinned` register equals userInit;
    - EFER = 0xD01 and `seg_hidden_bases[0..3] = 0`;
    - rflags bit 1 = 1, TF = 0, AC = 0.
  - `Frame s σ σ'`:
    - every memory key outside `memKey (dom s)` keeps its value or absence (the key set is tracked by size);
    - every non-Tracked register is unchanged;
    - rflags is unchanged outside `flagMask` = 0xCD5.
  - `SameDom s s'`.
  - `CanonSucc s'`: canonical pc and rsp.
  - `CodeFits`: every `byteAddr k j` with `j ≤ instrSize k` is canonical, one past the end included.
  - R, Frame, SameDom and CanonSucc are checked at every Kraken step boundary. CodeFits is checked once per layout.
- **Kraken `undefined`: resolved by search (§5.3), no masks.**
  - Bool and StatusFlags are fully enumerated. Words are tried at 0, all-ones and every GPR/zmm value of σ'.
  - A step passes if some resolution gives R(s', σ').
  - If any resolution makes a Kraken effect fail, `step1` is False and the run stops as "kraken error".
- **Choice sources** for the model's `[SailChoice]`:
  - `trivial` (undefined reads as 0);
  - `ones` (every undefined bit 1: bool true, int −1, nat 2^64−1);
  - `random` (seeded splitmix64).
- **Start states.**
  - Each program runs from its round-1 base state under all three sources.
  - It then runs from random start states, cycling through the three sources: 20 for the
    small programs, 3 for those that run keccak_f.
  - Random states draw all GPRs except rsp, all 32 zmm, the six status flags, the stack and
    heap contents, and the program arguments within the precondition: lengths, offsets and
    alignments, loop counts, memset's full 64-bit `c`, Hasher `pos` and `len`.
  - DF = 0 (ABI); rsp₀ is as in round 1.
  - Kraken's undefined values take the model's values (the search above); none is picked independently.

## 2. Results

**Totals (final run, `sat2-work/final`, Lockstep.lean sha256 d99e96d4…).**
- 28 programs and 533 runs: 84 from base states (28 × 3 choice sources) and 449 from random start states.
- 138,042 Kraken steps against 138,151 model steps.
- R and the Frame/SameDom/CanonSucc checks: 0 violations. R(s₀, σ₀) held in 533/533 runs.
- Model errors: 0 outside the two I-1 tests. Kraken errors: 0 outside the C-10 test.
- Postconditions (Python, from each run's own initial state): 533/533 true.
- Per-clause mutation self-test: 64 mutations from each of the 84 base states, 5,376 in all,
  each reported under its expected clause (0 failed). The 64 are:
  - 41 of `(s, σ)` (R and UserMode64);
  - 12 of `σ'` (Frame);
  - 3 of `s'` (SameDom);
  - 5 of `s'` (CanonSucc);
  - 3 of the layout (CodeFits).
  The unmutated pairs and the mutations R and Frame allow are included, and they must come back clean.
- Kraken `undefined`: 55,206 steps contained at least one undefined value, all Bool (flags).
  - Resolutions in the traced runs: trivial 18,211 to 0.
  - ones 9,105 to 1.
  - random 4,478 to 1 and 4,627 to 0.
  - Every one was matched.
- The 22 round-1 programs, base state, trivial source, give step counts identical per program
  to round 1: 6,457 Kraken / 6,462 model steps. (SATISFIABILITY.md and DESIGN §5.5 say 6,473 /
  6,478; their own `results/summary.json` sums to 6,457 / 6,462. That is an arithmetic slip in
  the old text.)

| program | runs (random) | base: Kraken / model steps | all runs: Kraken / model steps | steps with undefined | violating runs | how the runs end |
|---|---|---|---|---|---|---|
| memcpy (upstream text) | 23 (20) | 82 / 82 | 3188 / 3188 | 0 | 0 | ret to ra |
| memcpy_n0 | 23 (20) | 4 / 4 | 92 / 92 | 0 | 0 | ret |
| swap | 23 (20) | 3 / 3 | 69 / 69 | 69 | 0 | end of program |
| p2 | 23 (20) | 4 / 4 | 92 / 92 | 23 | 0 | end |
| p2_jump | 23 (20) | 6 / 6 | 138 / 138 | 0 | 0 | end |
| p3 (rbx random 0..5) | 23 (20) | 19 / 19 | 332 / 332 | 0 | 0 | end |
| p5 | 23 (20) | 3 / 3 | 69 / 69 | 0 | 0 | end |
| p6 | 23 (20) | 3 / 3 | 69 / 69 | 0 | 0 | end |
| p7 | 23 (20) | 4 / 4 | 92 / 92 | 0 | 0 | end |
| move_2_regs_to_heap | 23 (20) | 4 / 4 | 92 / 92 | 0 | 0 | end |
| sib_example | 23 (20) | 4 / 4 | 92 / 92 | 0 | 0 | end |
| alu_mem_example | 23 (20) | 4 / 4 | 92 / 92 | 0 | 0 | end |
| dynamic_stack_example | 23 (20) | 9 / 9 | 207 / 207 | 0 | 0 | end |
| sysv_inc | 23 (20) | 7 / 7 | 161 / 161 | 0 | 0 | ret |
| win64_inc | 23 (20) | 8 / 8 | 184 / 184 | 0 | 0 | ret |
| win64_spill | 23 (20) | 5 / 5 | 115 / 115 | 0 | 0 | ret |
| flags_mix | 23 (20) | 27 / 32 | 621 / 736 | 230 | 0 | ret (rep movsb: count+1 model steps) |
| corpus_memcpy | 23 (20) | 117 / 117 | 5011 / 5011 | 115 | 0 | ret |
| corpus_memcpy_aligned | 23 (20) | 26 / 26 | 910 / 910 | 112 | 0 | ret |
| corpus_memset | 23 (20) | 86 / 86 | 3994 / 3994 | 92 | 0 | ret |
| corpus_memset_aligned | 23 (20) | 28 / 28 | 804 / 804 | 109 | 0 | ret |
| corpus_keccak_f | 6 (3) | 6004 / 6004 | 36024 / 36024 | 17976 | 0 | ret |
| **new** corpus_hasher_update (no absorb) | 23 (20) | 142 / 142 | 5186 / 5186 | 138 | 0 | ret |
| **new** corpus_hasher_update_absorb | 6 (3) | 6450 / 6450 | 40260 / 40260 | 18156 | 0 | ret |
| **new** corpus_hasher_finalize | 6 (3) | 6694 / 6694 | 40139 / 40139 | 18186 | 0 | ret |
| **new** i1_ret_noncanonical_target | 3 (0) | 1 / fault | — | 0 | — | expected I-1 (below) |
| **new** i1_ret_noncanonical_rsp | 3 (0) | 1 / fault | — | 0 | — | expected I-1 (below) |
| **new** c10_movaps_unaligned | 3 (0) | 1 / 1, then Kraken False | — | 0 | — | expected C-10 (below) |

**New corpus programs (task 3c).**
- `Hasher::update` + memcpy + keccak_f, and `Hasher::finalize` + memcpy + memset + keccak_f,
  are cut from the signatures corpus (sha256 4cd020e3…, identical to leanVM's
  `signatures-x86_64.s`) by `extract_fns.py`.
- They read GOT slots: `movq memcpy@GOTPCREL(%rip), %rbp` followed by `callq *%rbp`, and
  `callq *memcpy@GOTPCREL(%rip)` / `callq *memset@GOTPCREL(%rip)`. The fork parses these as `gotSlot`.
- The slots (0x600000, 0x600008) are in dmem and hold the callees' label addresses. keccak_f's
  192-byte round-constant rodata is a data directive and is also in dmem.
- The panic paths become `ud2` stubs; no run reaches them.
- Random states vary `pos` (0..135), `len`, the data alignment and every byte. Postconditions
  are checked against a Python sponge with reference Keccak-f, and against the 32-byte digest
  for `finalize`.

**Fault injection and Kraken mutations (task 4, step level)** — `results/fault-injection2.json`:

| mutation | detected | note |
|---|---|---|
| swap, first `xor` patched to `add` (0x31→0x01) | 20/23 | missed only from the 3 base states (no carries, as in round 1); caught from every random state |
| swap, first `xor` patched to `sub` (0x31→0x29) | 23/23 | |
| Kraken: CF flipped after every `addq` (flags_mix) | 23/23 | `R.flags.cf` at step 2 |
| Kraken: CF flipped after `incl` (flags_mix) | 23/23 | `R.flags.cf` at step 15 |
| Kraken: every `undefined` fixed to 0 (`@fix-undef`; flags_mix, corpus_memset, keccak_f) | 45/69 | all 24 trivial-source runs miss it; all 45 ones/random runs catch it (`R.flags.af`/`.of`) |


## 3. Findings

1. **The literal `userInit` of §3.3 is satisfiable, and the model runs every program from it.
   No value faults or diverges.**
   - R(s₀, σ₀) held in all 533 runs.
   - The exact mode pin held at every boundary of every run: no instruction in these programs
     writes a `Pinned` register, the msrs, the selector bases or TF/AC.
   - At σ₀, under all three sources: `n64_bit_modep = true` (OpcodeExt.lean:84-93), CPL = 3,
     and `alignment_checking_enabled_p = false` (DecodingAndSpecUtils.lean:508-518, because AC = 0).
   - CS limit = 0 and the zero bases/limits are harmless, because `ea_to_la` in 64-bit mode does
     no limit check (Segmentation.lean:94-108).
   - E-1/F-3 are thereby answered for these 25 programs. §0's sentence can be restated for the
     relation as written, with the limits of §5 here.
2. **Caution: the CS attribute word is load-bearing in the encoding the design names.**
   - The model's `code_segment_descriptor_attributesbits` keeps L at bit 9
     (Structures.lean:496-497), not at the descriptor's bit 21 or 53.
   - My first hand-written probe used 0x209B. With it, `n64_bit_modep` is false, the model is in
     compatibility mode, and the first fetch raises `:SEGMENT-LIMIT-FAIL` (Segmentation.lean:127,
     with CS limit 0).
   - Built with the generated updaters, as §3.3 says, the value is 0x2FA, which works.
   - Suggest stating 0x2FA in §3.3 and making `n64_bit_modep userInit = true` part of the M2 lemma.
3. **The model's undefined flags come from `.nat`, not `.bool`/`.bit`.**
   - The chain is `undef_flg` → `undef_read` → `undef_read_logic` → `undefined_nat`, and the
     model takes bit 0 (RegisterReadersAndWriters.lean:353-361, Prelude.lean:59-60).
   - My first "all-ones" source returned nat = 0. For flags it then behaved exactly like the
     trivial source: every AF in its traces resolved to 0. I caught this from the resolution
     statistics and fixed the source to nat = 2^64−1.
   - For the theorem this is harmless (∀ SailChoice). For lockstep it is a trap: a test source
     must vary `.nat`, or it never moves a flag.
4. **`∀ [SailChoice]` is load-bearing, and the round-1 evidence could not have shown it.**
   - A Kraken that fixes the values the model leaves undefined (`@fix-undef`) passes every
     trivial-source run (24/24, including 8 full keccak_f runs). It fails every run under `ones` and `random`, at the first logic
     instruction or shift: `R.flags.af`, `R.flags.of`.
   - Round 1 used only the trivial source.
5. **Random start states remove the round-1 test-power caveat.** The `xor`→`add` patch is now
   caught from all 20 random states.
6. **I-1 through the harness (task 3d).** This reuses the instruction and the values of
   `issues/1-noncanonical-control-transfer/` (ForkRet.lean, XRet.lean); no proof was duplicated.
   - `ret` with `[rsp] = 0x0000_8000_0000_0000`:
     - Kraken steps to pc 0x800000000000;
     - the harness reports `CanonSucc.pc: 0x800000000000`;
     - the model raises `#GP :BAD-RETURN-ADDRESS TOS` (Subroutine.lean:206).
   - `ret` from rsp = 0x7FFF_FFFF_FFF8:
     - Kraken's rsp becomes 0x800000000000 (`CanonSucc.rsp`);
     - the model reports `:NON-CANONICAL-STACK-ADDRESS` (DecodingAndSpecUtils.lean:158).
   - Both appear under all three sources. Each run ends as "x86 fault where Kraken steps, and
     CanonSucc fails (excluded by step1C; issue I-1)".
   - Without `CanonSucc`, these are soundness counterexamples to step_sim; with it, the
     hypothesis is false and the case is excluded, as §2.5 intends.
7. **C-10 confirmed by execution.** `movaps %xmm0, (%rsp)` on a slot that is 8 mod 16:
   - Kraken reports `gp_unaligned 0x7ffecafee1d8 16`, so `step1` is False.
   - The model at userInit (CPL 3, CR0.AM = 1, AC = 0) executes it without a fault, and the mode
     clause holds afterwards.
   - Hardware would raise #GP. Soundness is unaffected, but the coverage consequence that C-10
     describes is real.
8. **GOT/rodata witness (G2 shape).**
   - The guard's dmem contents work for real leanVM code: GOT slots holding label addresses,
     rodata as both directives and dmem, and the red zone mapped.
   - No other clause needed adjusting.
   - For the as/ld route, `l@GOTPCREL` has to be printed as an absolute slot symbol, so that ld
     does not relax `movq …@GOTPCREL` to `leaq`. That would change semantics against Kraken,
     which loads from the slot.


## 4. What was checked against which R

- **R.** DESIGN.md §3.1 `R` with §3.3 `UserMode64`/`userInit`, `Frame` (§3.1), `SameDom` and
  `CanonSucc` (§2.1), and the `CodeFits` half of `Encodable`. The theorem's conclusion
  `R ∧ Frame ∧ SameDom` was checked at every boundary, and the hypothesis `CanonSucc` at every step.
- **Not checked:**
  - `Encodable`'s "encode isSome": there is no encoder yet, and the bytes are from GNU as + ld.
  - `ProgIn S`: S is not fixed yet.
  - `R_determines`, `R_total` and `step1C` as Lean statements; these are runs, not proofs.

## 5. Unverified / limits

- These are concrete runs. Random start states stay inside each program's precondition. Word
  undefineds are searched over a finite candidate set; none occurred in these programs, where
  all undefineds were flags.
- All addresses are in the lower canonical half. DF = 0 throughout. SSE was exercised only by
  `movaps`; there is no SSE arithmetic or AVX. String instructions were exercised only by `rep movsb` in flags_mix.
- The CPL-3 risk of §3.3 was tested only for the forms these programs use: mov/lea/ALU/shift/
  rotate/mul/imul/mulx/bswap/setcc/cmovcc/push/pop/call/ret/jmp/jcc/indirect call through a
  register and through a GOT slot/rep movsb/movaps. No instruction that reads CPL
  (`JumpAndLoop.lean`, far transfers, sysret) is in Kraken.
- The bytes are from GNU as, not from a verified encoder. They were not cross-checked against hardware or SDE.
- `xmss_verify` and `sphincs_verify` were not run. The two new corpus programs are their
  callees (`Hasher::update` and `Hasher::finalize`), with memcpy, memset and keccak_f.
- Bugs that Kraken and x86isa share remain invisible. The postconditions (reference Keccak and
  the sponge in Python) are the only independent check, and only of final values.
