# ISSUES: executable confirmation of review findings A-1/C-1 and B-1

Agent: ISSUE-CONFIRMATION, 2026-12-07.
- Reproduction folders: `/home/devops/riscv-fuzz/kraken-refinement/issues/{1-noncanonical-control-transfer,2-elf-witness-align-drift}/`.
  Each has a README, `repro.sh` and `repro.out`.
- Scratch: `$RUN/issues-work/`, where `$RUN` is this directory.
- No edits to kraken, leanVM or sail-x86-from-acl2; leanVM files were run from a read-only copy.
- Nothing committed.
- Side effects on shared builds:
  - built the root module `Out` (and `Out.Main`) of `kraken-refinement/vendor/x86isa`;
  - built `Kraken.Parser*` in `kraken-refinement/.lake/packages/Kraken`, through a path dependency
    of the ingest-count project.

  Both are additive: `lake build --no-build` in kraken-refinement still reports "All targets up-to-date".

---

## Issue 1 (A-1 / C-1): no canonicity check on control transfers and RSP updates in Kraken. CONFIRMED

### Confirmed (machine-checked or executed)

**Kraken proves that `ret` lands on a non-canonical pc, on both targets.** The Lean files below have
no `sorry` and no `native_decide`. Axioms: `propext, Classical.choice, Quot.sound`.
- **Fork 6930e39c** (`issues/1-…/ForkRet.lean`, `timeout 900 lake env lean` in kraken-refinement, v4.36.0):
  ```lean
  def sBad : MachineData := { regs := { rsp := 0x1000 }, dmem := (0x0000800000000000 : UInt64).At (0x1000 : BitVec 64) }
  theorem ret_to_noncanonical_eventually [Layout] [Labels] :
      Eventually (step1 retExe) (fun s' => s'.pc = 0x0000800000000000) ⟨sBad, 0x20⟩
  theorem ret_rsp_noncanonical [Layout] [Labels] :   -- rsp = 0x00007FFFFFFFFFF8, [rsp] = 0x20
      step1 retExe ⟨sTopOfStack, 0x20⟩ (fun s' => s'.pc = 0x20 ∧ s'.data.regs.get64 .rsp = 0x0000800000000000)
  theorem jmp_to_noncanonical [Layout] [Labels] :    -- jmp *%rax
      step1 jmpExe ⟨{ regs := { rax := 0x0000800000000000 } }, 0x20⟩ (fun s' => s'.pc = 0x0000800000000000)
  ```
  The generic lemma `ret_step` says that whatever 8 bytes sit at rsp become pc, for every
  `[Layout] [Labels]`, and so for every `Host`.
- **Upstream 566929d1** (`UpstreamRet.lean`, compiled in `$RUN/sat-work/kraken`): the same three
  theorems, plus `ret_to_noncanonical_eventually'` over `retProg.toExecutable` for a concrete
  `Layout retProg` (start 0x20, size 1). That is the exact shape `refinement` would consume.

**x86isa faults on the same bytes from the related state.** The state is rip = Kraken pc = 0x20,
with equal GPRs and the dmem bytes at `memKey`. The setup is the satisfiability harness's
UserMode64, in both the vendored v4.36 model (`XRet.lean`) and the v4.29 model (`XRet_v429.lean`).
```
ret, [rsp=0x1000]=0x30 (control): OK rsp=0000000000001008 rip=000000000030 ms_reg=false fault_reg=false
ret, [rsp=0x1000]=0x0000800000000000: ERROR model exception: Fault: (!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS TOS)
ret, rsp=0x00007ffffffffff8, [rsp]=0x20: ERROR model exception: Model error: :NON-CANONICAL-STACK-ADDRESS
jmp *%rax, rax=0x0000800000000000: ERROR model exception: Fault: (!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS JMP-ADDR)
call *%rax, rax=0x0000800000000000: ERROR model exception: Fault: (!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS CALL-RIP)
pop %rax, rsp=0x00007ffffffffff8: ERROR model exception: Model error: :NON-CANONICAL-STACK-ADDRESS
```
So for `step1 retExe ⟨sBad,0x20⟩ Q` with `Q := (·.pc = 0x0000800000000000)`, no x86isa run of
n ≥ 1 steps succeeds. n = 0 needs `Q s`, but s.pc = 0x20. In addition, `R s' σ'` would require
pc' to be canonical. **`step_sim` and `refinement` as sketched in CONTEXT/DESIGN are false.** The
counterexample state satisfies every clause of R: every dmem key is canonical, and the code byte
at 0x20 is outside dmem.

Not shown on the Kraken side in Lean: `call *%rax` and `pop`/`push` at the RSP boundary. They go
through the same unchecked code (`Semantics.lean` `.call`: `jmp (.ofBitVec a)`; `.pop`/`.push`:
`rsp ± w.bytesv`), so this is inferred from reading the code.

### leanVM: `verify_correct` (formal/lean_sig_asm/NativeRustcX64/Xmss.lean:136-177; `verify_confined` :221ff is the same)

Checked by reading the statement. `retAddr : Int64` appears only in
`hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec))`
and in the conclusion `finalState.pc = retAddr`. No other hypothesis mentions it. `StackOk`
(formal/elf/Elf/X64/Basic.lean:73) only requires `n ≤ rsp`, `rsp + 8 ≤ 2^64` and the stack bytes mapped.
`ReadOnlyBuf`/`GotSlotsOk` constrain other addresses. `grep -i canonical` over formal/lean_sig_asm
and formal/elf finds nothing.
- **Nothing forces `retAddr` to be canonical.**
- **Nothing forces rsp, the stack span, or any buffer address to be canonical either.** For
  example, rsp = 0x0000_8000_0000_2000 satisfies `StackOk`.
- The witnesses that `elf_witness.py` emits happen to be canonical: ret = 0x12345678, and the
  stacks at 2^64 − 8 lie in the canonical upper half.

**Consequence.** For a non-canonical `retAddr` the hypotheses are satisfiable, and the conclusion
says the machine reaches `pc = retAddr`. On hardware (and in x86isa) the final `ret` raises #GP, so
the conclusion describes a state no real execution reaches. The same holds for any non-canonical
rsp: the first `push`/`call` faults.

**Soundness bug, or harmless over-approximation? Both sides.**
- *Harmless for leanVM's purpose.* `Eventually` here is a partial-correctness-style
  over-approximation: Kraken allows behaviours hardware does not have. Every caller that actually
  runs the code has a canonical return address and stack, because Linux maps nothing at
  non-canonical addresses and the `call` that entered `xmss_verify` already succeeded. So the
  theorem's content (RAX = the verifier's answer, framing, callee-saved registers) is true of every
  real run. The only false part is about inputs that cannot occur.
- *A soundness bug of the model.* Kraken claims to be an x86-64 semantics. Under it,
  `Eventually … (pc = retAddr)` is provable where x86-64 has no such execution. The Kraken step
  relation is **not** a sound abstraction of x86 for these states: "Kraken succeeds where x86
  faults". That is exactly the over-specification class the refinement theorem must reject. Any
  composition that trusts a Kraken conclusion about pc/rsp values without adding canonicity is
  unsound. Examples: chaining into a caller's proof, or transferring to x86isa. Because leanVM's
  statement is quantified over all `retAddr`, it does assert something false about hardware for
  part of its domain.

  The defect is cheap to fix on either side:
  - the leanVM side can add `Canonical retAddr` and canonical-stack hypotheses, which every real
    caller satisfies;
  - the Kraken side can make a non-canonical target or rsp `False` (or a fault effect).

### Fix options (choosing one changes the statement and needs the user)

1. **Kraken-side check, reported upstream and to the fork.** In `.ret`/`.jmp`/`.call`, a
   non-canonical target gives `.unimplemented`/a new `gp_noncanonical` effect, so it is `False`
   under `All`. Likewise for `push`/`pop`/`call`/`ret` when the new rsp is non-canonical. leanVM's
   proofs would then need `Canonical retAddr` and a canonical stack. Their witnesses already satisfy
   both.
2. **Refinement over a guarded transition** (no Kraken change):
   `Eventually (fun s Q => step1 e s (fun s' => Q s' ∧ Canonical s'.pc ∧ CanonicalRsp s')) post s`.
   Add a lifting lemma from `Eventually (step1 e)` plus the leanVM-side hypotheses
   (`Canonical retAddr`, stack span inside the lower canonical half) to it.
3. **Weaker conclusion**: a disjunction with "x86isa raised a canonicity #GP/model error at a
   control transfer or RSP update". This needs explicit user agreement.
4. In all cases, `Encodable`/`CodeAt` should require every direct branch target and label to be
   canonical (A-1, counterexample 4).

---

## Issue 2 (B-1): leanVM's ELF witness gives the wrong layout after a zero-byte `.p2align`. CONFIRMED (one sub-step inferred)

### Confirmed (executed)

- Tools on this host:
  - GNU as/ld/objdump 2.42;
  - no clang, no llvm-mc;
  - **rustc 1.99.1** (LLVM 23.1.1, leanVM's pin) with the musl target;
  - **nightly-2026-10-03 llvm-tools**: `llvm-objdump`/`llvm-objcopy` 23.1.1;
  - `rust-lld`.
- **LLVM path**, following leanVM `empirical-check.sh` step 4c:
  - `.s` → object through LLVM MC, using rustc `global_asm!(include_str!(…), options(att_syntax, raw))`
    and `-x86-relax-relocations=false` (script `llvm-mc-via-rustc.sh`, a stand-in for `clang -c`);
  - `llvm-objcopy --keep-global-symbol=xmss_verify …`;
  - `rust-lld -flavor gnu --no-relax`.
- **GNU path**: `as -mrelax-relocations=no` and `ld --no-relax -static`.
- `elf_witness.py --scheme xmss --arch x86_64` ran **unmodified** (read-only copy of leanVM's
  formal/{lean_sig_asm,elf}) on both ELFs. Both runs printed:
  `OK …: 8 functions byte-identical, 1 rodata sections verified, 2 GOT slots R_X86_64_RELATIVE/local`,
  and wrote the Host witness.
- Asm sha256 is 4cd020e3… (the pinned one).
- **Zero-byte aligns**: LLVM `llvm-objdump -d -j .text.xmss_verify` on the object shows
  `db: leaq 0x70(%rsp),%rbx` (5 bytes) followed directly by `e0: leaq 0x208(%rsp),%r14`, with no
  NOP. Both `.p2align 4` sites emit 0 bytes with both assemblers:
  - line 2482 in xmss_verify;
  - line 4328 in wots_leaf.
- **Count mismatch**: in leanVM's own ingestion (RustcIngest, elaborated under Lean v4.36.0,
  `issues/2-…/ingest/Count.lean`):
  - xmss_verify: `(219, 214)`, i.e. 219 directives and 214 `.instr`, with `nopalign` at index 52;
  - wots_leaf: `(588, 570)`, with `nopalign` at 447.

  The witness emits 213 and 569 sizes. For the other 6 functions the counts match and the layout
  is exact (control).
- **First diverging instruction** (LLVM link; GNU link identical with base 0x4044e0/0x4058f0):
  ```
  xmss_verify [52] line 2482 .p2align 4      witness 0x204b40/8   real 0x204b40/0   <== first wrong size
              [53] .LBB4_2: (.LXmssVerify_2) witness 0x204b48     real 0x204b40     <== first wrong address
              [54] leaq 520(%rsp),%r14       witness 0x204b48/3   real 0x204b40/8
              last retq                      witness 0x204def/1   real 0x204dee/1
              166 of 219 directives misplaced; byteLen 912 vs ELF 911
  wots_leaf   [447] line 4328 .p2align 4     witness 0x2067f0/5   real 0x2067f0/0
              [449] movl $200,%edx           witness 0x2067f5/8   real 0x2067f0/5
              140 of 588 directives misplaced; byteLen 3228 vs ELF 3227
  ```
  After the empty align, the witness puts each directive at the real address of its successor,
  and gives the last instruction size 1 (the fallback).

### Adaptations needed for GNU tools (copies only; the LLVM path needed none beyond the clang stand-in)

1. GNU as 2.42 rejects LLVM's DWARF-5 `.file N "dir" "file"`. The numbered `.file` lines and 8
   `.loc` lines are dropped (no code bytes).
2. `main.s` needs `.note.GNU-stack`, otherwise `check-linked-elf.py` rejects the executable stack.
3. GNU objdump runs with `--insn-width=16`. Without it, instructions longer than 7 bytes wrap
   onto byte-only lines that the script's regex counts as instructions.
4. GNU's padding NOP spellings (`cs nopw`, `data16 cs nopw`, `xchg %ax,%ax`) are renamed to
   `nopw`/`nop`. The script recognises only text starting with `nop` or `data16 nop`. Without this
   rename, the GNU run shows an *additional, spurious* drift starting at wots_leaf line 3996 (a
   15-byte align split 11+4). This is worth noting to leanVM as a second fragility of the NOP
   merge: it depends on the disassembler's spelling.

### Inferred (not executed)

- **`flatSecsOk realLayout realSecs 0 = true` still passes.** It was recomputed from the Lean
  definitions:
  - `byteLen := instrByteLen prog sizes` equals `progByteSize` by construction;
  - `xmss_verify` ends at 0x204df0, which is ≤ keccak_f's 0x204e30;
  - `wots_leaf` is the last section.

  The generated witness was not elaborated: that needs leanVM's full lean_sig_asm build (mathlib,
  CompPoly, VCVio…), which was not attempted.
- **Effect on leanVM's theorems.** `verify_correct` is proved for every `Host` with `Placed`, so
  its instantiation on this witness is still a true Lean theorem. But it is about a Host whose
  layout differs from the ELF in 306 directives. The claim "instantiates `verify_correct` on the
  real linked ELF" holds for a different address assignment. Inferred: return addresses pushed by
  `call`s in the shifted regions (e.g. `callq keccak_f` in the `.LBB4_2` loop) differ from the
  hardware's. Label-relative (`rip`+label) data addresses do not depend on pc in Kraken, so the
  functional result is unaffected.
- **For the refinement project.** At the true layout, `Encodable` needs size 0 for these two
  `nopalign`s, which `instrSize_pos` forbids (A-4). At the witness's layout, the byte check against
  the ELF fails from 0x204b40 on.

### Fix options

1. **In elf_witness.py / ElfWitness.lean**: assert `len(sizes) == #.instr directives` per function,
   and fail instead of zipping. That alone turns the silent drift into an error.
2. **Allow size 0 for `.nopalign`** in the Kraken fork. Make alignment a zero-or-more-byte
   directive instead of an `Instr` under `instrSize_pos`. Then the witness can emit 0 for empty
   aligns: compute the expected padding from the address rather than from the disassembly.
3. **Normalise the program**: erase aligns whose padding is 0 at the real layout. Prove the small
   Kraken transfer lemma that `nopalign` is `next s`, so `Eventually` carries across the erasure.
4. **Avoid in-body aligns at the source**: `-C llvm-args=-align-loops=1`. A one-function test with
   rustc 1.99.1 gave 2 in-body `.p2align` without the flag and 0 with it. The flag changes the
   pinned assembly, so leanVM would have to re-pin and re-check its proofs.
