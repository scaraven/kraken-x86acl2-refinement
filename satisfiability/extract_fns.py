#!/usr/bin/env python3
"""Extract several functions (and the read-only data they reference) from a rustc/LLVM .s
file into one Kraken-parseable program (round 2; extract_fn.py is the one-function version).

Usage: extract_fns.py <corpus.s> <out.s> <symbol> [<symbol> ...]

- Each function: instructions and local labels from `<symbol>:` to its `.Lfunc_endN:`, with
  `.cfi_*`, `#` comments, `.p2align` and `.Lfunc_begin` dropped (as extract_fn.py).
- `.Lanon.*` rodata is appended as `anon_<k>:` + `.quad`/`.long`/`.short` words.
- A direct call/jump target that is not defined in the program (the panic paths
  `slice_index_fail`, `panic_fmt`) becomes a stub label followed by `.short 2831`, i.e. the
  bytes 0f 0b (`ud2`) as a data directive, the way leanVM's ingest emits trap entries.
  Reaching it is `unimplemented` (False) in Kraken; no run reaches it.
- `sym@GOTPCREL` operands are kept: the fork parses them as `gotSlot sym`.
"""
import re, sys
sys.path.insert(0, __import__("os").path.dirname(__file__))
from extract_fn import unescape


def body_of(lines, sym):
    start = lines.index(f"{sym}:")
    body = []
    for l in lines[start:]:
        t = l.strip()
        if re.match(r"\.Lfunc_end\d+:", t):
            break
        if not t or t.startswith((".cfi", "#", ".p2align", ".Lfunc_begin")):
            continue
        body.append(l)
    return body


def main(src, dst, *syms):
    lines = open(src).read().splitlines()
    body = []
    for s in syms:
        body += body_of(lines, s)
    text = "\n".join(body)
    defined = {l.strip()[:-1] for l in body if l.strip().endswith(":")}
    targets = set(re.findall(r"^\s*(?:callq|jmp|j[a-z]+)\s+([A-Za-z_.$][\w.$]*)\s*$", text, re.M))
    stubs = sorted(t for t in targets if t not in defined)
    anons = sorted(set(re.findall(r"(\.Lanon\.[A-Za-z0-9_.]+)", text)))
    ren = {a: f"anon_{k}" for k, a in enumerate(anons)}
    for a in sorted(anons, key=len, reverse=True):
        text = text.replace(a, ren[a])
    out = [text]
    for st in stubs:
        out += [f"{st}:", "\t.short\t2831"]
    for a in anons:
        i = lines.index(f"{a}:")
        m = re.match(r'\s*\.(ascii|asciz)\s+"(.*)"\s*$', lines[i + 1])
        if not m:
            sys.exit(f"unsupported data definition for {a}: {lines[i + 1]}")
        data = unescape(m.group(2)) + (b"\0" if m.group(1) == "asciz" else b"")
        out.append(f"{ren[a]}:")
        k = 0
        while k < len(data):
            for w, d in ((8, ".quad"), (4, ".long"), (2, ".short")):
                if len(data) - k >= w:
                    out.append(f"\t{d}\t{int.from_bytes(data[k:k + w], 'little', signed=True)}")
                    k += w
                    break
            else:
                sys.exit(f"{a}: odd trailing byte")
    res = "\n".join(out).replace("\t", " ")
    res = "\n".join(("  " + l.strip()) if not l.strip().endswith(":") else l.strip() for l in res.splitlines())
    open(dst, "w").write(res + "\n")
    print(f"{dst}: {len(syms)} functions, {len(anons)} rodata blocks, stubs {stubs}")


if __name__ == "__main__":
    main(*sys.argv[1:])
