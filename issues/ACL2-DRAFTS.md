# Issues for acl2/acl2

Posted 2026-12-09: I-9 as [acl2/acl2#2122](https://github.com/acl2/acl2/issues/2122), I-1b as [acl2/acl2#2123](https://github.com/acl2/acl2/issues/2123).

| draft | bug | reproducer |
|---|---|---|
| `9-model-sse-align/drafts/acl2-issue.md` | I-9: misaligned `movaps`/`movapd`/`movdqa`, legacy-SSE `paddd`/`pshufd` complete instead of #GP(0) | `9-model-sse-align/drafts/movaps_align.c` (`.out`) |
| `1-noncanonical-control-transfer/drafts/acl2-issue.md` | I-1b: a `ret` that leaves RSP non-canonical is a model error, and such a `pop` raises #SS(0); hardware completes both and raises #SS only on the next access | `1-noncanonical-control-transfer/drafts/rsp_noncanonical.c` (`.out`) |
| `111-model-btc-addr32-wrap/drafts/acl2-issue.md` (posted 2026-12-11 as [acl2/acl2#2125](https://github.com/acl2/acl2/issues/2125); body as posted in `posted-body.md`) | I-111: `bt`/`bts`/`btr`/`btc [m], r` at address size 32 do not wrap the bit address at 2^32 | `111-model-btc-addr32-wrap/drafts/btc_addr32_wrap.c` (`.out`); ACL2 `acl2-runs/caseC.lsp` D1–D4 |
| `110-model-btc-bitstring-width/drafts/acl2-issue.md` (posted 2026-12-11 as [acl2/acl2#2126](https://github.com/acl2/acl2/issues/2126); body as posted in `posted-body.md`) | I-110: `bt`/`bts`/`btr`/`btc [m], r` access one byte, so a word straddling a hole does not fault (allowed by the SDM's "may"; fidelity) | `110-model-btc-bitstring-width/drafts/btc_word_access.c` (`.out`); ACL2 `acl2-runs/caseC.lsp` C1–C3 |
| `160-model-no-osxsave-ud/drafts/acl2-issue.md` (posted 2026-12-11 as [acl2/acl2#2127](https://github.com/acl2/acl2/issues/2127); body as posted in `posted-body.md`) | I-160: VEX/EVEX vector instructions raise no #UD for CR4.OSXSAVE = 0 or XCR0 lacking the state | ACL2 `acl2-runs/caseC.lsp` E1–E3 (no silicon reproducer is possible from user space) |

Not drafted, and why:

- I-6 (narrow rotates) and I-7 (ymm store) are in the Sail translator (rems-project/sail-x86-from-acl2), which is out of scope as stale. ACL2 itself is correct for both.
- I-8 (`bts`) was lean-sail's `set_slice_int` at the pinned v6 (`c816ea7a`). Upstream lean-sail `main` already replaces only `len` bits at `lo`, so it is fixed there. ACL2 is correct.
- Kraken: I-1a (#301, fix #313), I-4 (#303), I-5 (#310), #290 and #291 are already filed.
- leanVM: I-2 is fixed by #992, on the branch of #990.

Duplicate check (2026-12-09): no acl2/acl2 issue matches. I searched for movaps, alignment, misaligned, canonical, #GP, rsp and x86, and read #1528 (other instructions) and #2066 (bt memory base, fixed).

ACL2 has no CONTRIBUTING file, no issue template and no rule on AI-written content (`how-to-contribute` in `books/system/doc/acl2-doc.lisp`). Bugs go to GitHub Issues, and fix PRs target the `testing` branch.

Before posting:

1. Read the draft and rewrite in your own words wherever it does not sound like you.
2. Fill in the `<<…>>` placeholders: your own text above the disclosure, the disclosure line (what you checked yourself), and the attached `.c` file and ACL2 script. The generated text is inside the "generated report" `<details>` block.
3. Run the reproducer yourself.
4. The ACL2 model output in "The model:" comes from `issues/acl2-runs/`. Rerun it if you want to quote it as your own.
5. ACL2's canonical width is 48 bits; the host here has 5-level paging (57 bits). The hardware example uses 2^56, which is non-canonical at both widths. The model runs use 2^47.
