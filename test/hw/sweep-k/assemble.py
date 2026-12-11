#!/usr/bin/env python3
"""Bytes for the printer-path cases of SweepEmit.lean (column `ATT:<text>`).

  python3 -I assemble.py CASES.tsv WORKDIR > WORKDIR/asm.tsv

Collects every distinct AT&T text, assembles all of them with GNU as (one file, one label per
line; lines GNU as rejects are dropped and reported as `gnu-reject`), and again with LLVM MC
(rustc's `global_asm!`, `../../genc/rustc_as.sh`; lines it rejects are `llvm-reject`). Output:
one line per text: text \t gnu-hex|- \t llvm-hex|- \t verdict, with verdict `same` (both
assemblers give the same bytes), `differ`, `gnu-only`, `llvm-only` or `none`. The texts are
position independent: the cases put no label or `rip` target in a printer-path text except
`disp(%rip)` with a literal displacement, which both assemblers encode as that displacement."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RUSTC_AS = os.path.join(HERE, "..", "..", "genc", "rustc_as.sh")


def assemble(texts, work, tag, tool):
    """Assemble `texts`; return {index: bytes} for the lines the tool accepts."""
    keep = list(range(len(texts)))
    for _ in range(40):
        src = os.path.join(work, f"{tag}.s")
        with open(src, "w") as f:
            f.write(".text\n")
            for i in keep:
                f.write(f"k{i}: {texts[i]}\n")
            f.write(f"kend: nop\n")
        obj = os.path.join(work, f"{tag}.o")
        if tool == "gnu":
            p = subprocess.run(["as", "--64", "-o", obj, src], capture_output=True, text=True)
        else:
            p = subprocess.run(["bash", RUSTC_AS, src, obj, "att"], capture_output=True, text=True)
        if p.returncode == 0:
            break
        bad = set()
        for m in re.finditer(r"\.s:(\d+): Error", p.stderr):
            bad.add(int(m.group(1)))
        # rustc reports the global_asm line inside the included file as `<inline asm>:LINE:COL`
        # (one line above the file's: rustc's wrapper adds a first line)
        for m in re.finditer(r"--> <inline asm>:(\d+):\d+", p.stderr):
            bad.add(int(m.group(1)) - 1)
        if not bad:
            sys.stderr.write(p.stderr[-4000:])
            raise SystemExit(f"{tool}: failed without line numbers")
        # line 1 is `.text`; line n+2 is keep[n]
        drop = {keep[n - 2] for n in bad if 2 <= n < len(keep) + 2}
        keep = [i for i in keep if i not in drop]
    else:
        raise SystemExit(f"{tool}: did not converge")
    nm = subprocess.run(["nm", obj], capture_output=True, text=True, check=True).stdout
    off = {}
    for line in nm.splitlines():
        a, _, name = line.split()
        off[name] = int(a, 16)
    binf = os.path.join(work, f"{tag}.bin")
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", obj, binf], check=True)
    blob = open(binf, "rb").read()
    out = {}
    order = keep + ["end"]
    for n, i in enumerate(keep):
        a = off[f"k{i}"]
        b = off[f"k{order[n + 1]}"]
        out[i] = blob[a:b]
    return out


def main():
    cases, work = sys.argv[1], sys.argv[2]
    texts = []
    seen = set()
    for line in open(cases):
        f = line.rstrip("\n").split("\t")
        if len(f) > 3 and f[3].startswith("ATT:"):
            t = f[3][4:]
            if t not in seen:
                seen.add(t)
                texts.append(t)
    gnu = assemble(texts, work, "gnu", "gnu") if texts else {}
    llvm = assemble(texts, work, "llvm", "llvm") if texts else {}
    for i, t in enumerate(texts):
        g, l = gnu.get(i), llvm.get(i)
        if g is not None and l is not None:
            v = "same" if g == l else "differ"
        elif g is not None:
            v = "gnu-only"
        elif l is not None:
            v = "llvm-only"
        else:
            v = "none"
        print(f"{t}\t{g.hex() if g is not None else '-'}\t{l.hex() if l is not None else '-'}\t{v}")


if __name__ == "__main__":
    main()
