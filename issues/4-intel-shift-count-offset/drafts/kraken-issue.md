<!--
DRAFT: a new issue for https://github.com/AeneasVerif/kraken. Not posted.
Duplicate search (2026-12-07, gh issue list --state all, queries: "shift count", "Intel printer",
"OFFSET", "PrintIntel", "ShiftCountExpr", "shl", "intel syntax"): no issue covers this.
Closest: #290, #291 (other printer bugs), #302 (shl flags, semantics).

Suggested title:
  x86-64 Intel printer prints a symbolic shift count without `OFFSET`, so `shl rbx, L` reads `L` as memory

Kraken CONTRIBUTING.md ("Automatically generated content") requires:
  - generated prose in GitHub text goes inside a <details> block, so nobody has to guess what is human;
  - the workflow and the parts it produced are disclosed;
  - the author has reviewed, understood and can defend everything;
  - a human reply gets a human reply (no automated follow-up).
So, before posting:
  1. Rewrite the visible part above the <details> block in your own words. The text there is only a
     suggestion and was itself generated.
  2. Fill in the disclosure line: say what you checked yourself.
  3. Run the reproducer: issues/4-intel-shift-count-offset/repro.sh /path/to/upstream/kraken
     and compare with repro.out. Look at the fix (fix.diff) yourself.
  4. Delete this HTML comment.
-->

The Intel printer prints an `imm8` shift count with plain `toString` ([`PrintIntel.lean` L124-126](https://github.com/AeneasVerif/kraken/blob/120924f904a2c541a446c2cd898a24b44c0181a7/Kraken/X64/PrintIntel.lean#L124-L126)). For a label this gives `shl rbx, L`. In Intel syntax a bare symbol is a memory operand, which is why `Operand.toStr` ([L106-110](https://github.com/AeneasVerif/kraken/blob/120924f904a2c541a446c2cd898a24b44c0181a7/Kraken/X64/PrintIntel.lean#L106-L110)) adds `OFFSET`. The AT&T side is fine: `shlq $L, %rbx` parses, and `att2intel` turns it into `shl rbx, L`. GNU as rejects that text. LLVM MC accepts it without a warning as a different instruction, the APX form `shl rbx, QWORD PTR [L], 1`.

Impact is small: the count is 8 bits, so few labels fit. We found it with a randomized printer test, not in real code.

Possible fix: `| .imm8 v => (Operand.imm (w := .W8) v).toStr`. That is the same pattern as the `BitOffset` printer in draft PR #274. It prints `shl rbx, OFFSET L` and leaves integer counts and `cl` unchanged.

Disclosure: Claude Code (Claude Opus 5.5) wrote the randomized printer test that found this, the reproduction, and everything inside the details block. I checked: _<fill in>_.

<details>
<summary>generated explanation</summary>

### Reproduction

On `main` (`120924f9`), Lean `nightly-2026-09-21`, in a scratch Lake project that requires Kraken:

```lean
import Kraken.X64.PrintATT
import Kraken.X64.Parser

def k : Instr := .regular .W64 .W64 (.shl (.reg .rbx) (.imm8 (.label "L")))
#eval Kraken.X64.ATT.instr k   -- "shlq $L, %rbx"
#eval toString k               -- "shl rbx, L"
#eval do let p ← Kraken.X64.Parser.parse (Kraken.X64.ATT.instr k); pure (p == [Kraken.Directive.instr k])  -- true
def m : Instr := .regular .W64 .W64 (.mov (.reg .rbx) (.imm (.label "L")))
#eval toString m               -- "mov rbx, OFFSET L"
```

The same through `att2intel`:

```
$ printf 'shlq $L, %%rbx\nL:\nnop\n' > in.S && lake exe att2intel in.S
.intel_syntax noprefix
shl rbx, L
L:
.nops 1
```

### Assemblers

Input: `.intel_syntax noprefix`, `shl rbx, L`, `L: nop`.

| Assembler | Result |
|---|---|
| GNU as 2.42 (Ubuntu) | `Error: operand size mismatch for 'shl'` |
| LLVM MC 23.1.1 (via rustc 1.99.1 `global_asm!`) | `62 f4 e4 18 d1 24 25 <abs32 L>` (`R_X86_64_32S`), `shl rbx, QWORD PTR [L], 1`: an APX NDD shift of the memory at `L` by 1 into `rbx` |
| Both, on `shl rbx, OFFSET L` | `48 c1 e3 <L>` (`R_X86_64_8`), the same bytes as `shlq $L, %rbx` |

A label difference is printed as `shl rbx, (b - a)`. GNU reads that as an immediate. LLVM rejects it with "cannot use more than one symbol in memory operand". With the fix it becomes `OFFSET (b - a)`: GNU accepts it, and LLVM rejects it with "unexpected token!". LLVM's Intel parser rejects `OFFSET` of a label difference in every operand position, so this is not specific to shifts.

### The fix, checked

The one-line change above, applied to a copy of `main`, builds (`lake build Kraken.X64.PrintATT Kraken.X64.Parser att2intel`) and prints:

| Count | Before | After |
|---|---|---|
| `.imm8 (.label "L")` | `shl rbx, L` | `shl rbx, OFFSET L` |
| `.imm8 (.int64 3)` | `shl rbx, 3` | `shl rbx, 3` |
| `.imm8 (.int64 (-1))` | `shl rbx, -1` | `shl rbx, -1` |
| `.cl` | `shl rbx, cl` | `shl rbx, cl` |
| `.imm8 (.sub (.label "b") (.label "a"))` | `shl rbx, (b - a)` | `shl rbx, OFFSET (b - a)` |

`att2intel` on the input above then prints `shl rbx, OFFSET L`. The rest of Kraken (tests, proofs) was not rebuilt with the change. No upstream test prints a shift with a symbolic count.

### How it was found

A randomized printer test generated `Instr` values, printed them with both printers, assembled them with GNU as and LLVM MC, and compared the bytes with an independent encoder. The case came up in both runs of 3000 generated instructions (case #122 in the first run, #312 in the second).

### Not checked

- GNU Binutils newer than 2.42. Other assemblers.
- Other shift and rotate forms (`shr`, `sar`, `rol`, `shld`, …) individually. By reading `PrintIntel.lean` L170-178, they print the count through the same instance.

</details>
