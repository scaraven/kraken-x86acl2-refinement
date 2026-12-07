#!/usr/bin/env python3
"""Extract one function (and the read-only data it references) from a rustc/LLVM .s file
into a small self-contained file that Kraken's parser accepts.

Usage: extract_fn.py <corpus.s> <symbol> <out.s>

- Keeps the instructions and local labels from `<symbol>:` to its `.Lfunc_endN:`.
- Drops `.cfi_*`, `#APP`/`#NO_APP`, `.p2align` (Kraken would model alignment as `nopalign`,
  but `Kraken.Parser.stripDirectives` drops it too), `.Lfunc_begin/end` labels.
- Every `.Lanon.*` label the function references is appended after the function as
  `anon_<k>:` followed by `.quad`/`.long`/`.short` words holding the bytes of its
  `.ascii`/`.asciz` definition (little-endian), so rip-relative references resolve inside the
  Kraken program. The rodata thus becomes data directives of the program.
"""
import re, sys


def unescape(s):
    out, i = bytearray(), 0
    while i < len(s):
        c = s[i]
        if c != "\\":
            out.append(ord(c)); i += 1; continue
        n = s[i + 1]
        if n in "01234567":
            j = i + 1
            while j < len(s) and j < i + 4 and s[j] in "01234567":
                j += 1
            out.append(int(s[i + 1:j], 8) & 0xff); i = j
        else:
            out.append({"n": 10, "t": 9, "b": 8, "r": 13, "f": 12, "\\": 92, '"': 34, "'": 39}[n]); i += 2
    return bytes(out)


def main(src, sym, dst):
    lines = open(src).read().splitlines()
    start = lines.index(f"{sym}:")
    body = []
    for l in lines[start:]:
        t = l.strip()
        if re.match(r"\.Lfunc_end\d+:", t):
            break
        if not t or t.startswith((".cfi", "#", ".p2align", ".Lfunc_begin")):
            continue
        body.append(l)
    anons = sorted(set(re.findall(r"(\.Lanon\.[A-Za-z0-9_.]+)", "\n".join(body))))
    ren = {a: f"anon_{k}" for k, a in enumerate(anons)}
    text = "\n".join(body)
    for a in sorted(anons, key=len, reverse=True):
        text = text.replace(a, ren[a])
    out = [text]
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
                    # signed, so that 64-bit words stay inside Kraken's Int64 constants
                    out.append(f"\t{d}\t{int.from_bytes(data[k:k + w], 'little', signed=True)}")
                    k += w
                    break
            else:
                sys.exit(f"{a}: odd trailing byte (no .byte in Kraken's parser)")
    # Kraken's parser rejects tabs: one space between mnemonic and operands, two for indentation.
    res = "\n".join(out).replace("\t", " ")
    res = "\n".join(("  " + l.strip()) if not l.strip().endswith(":") else l.strip() for l in res.splitlines())
    open(dst, "w").write(res + "\n")


if __name__ == "__main__":
    main(*sys.argv[1:])
