#!/usr/bin/env python3
"""Gate G-parse driver: assemble every case's text with GNU as and LLVM MC, link, extract.

Usage: drive.py OUT [JOBS]
  OUT holds cases.jsonl (gen.py or corpus.py). Writes OUT/res_<asm>_<chunk>.json and
  OUT/nchunks, read by `gparse check`.

The cases are split into chunks of CHUNK cases. For each chunk and assembler it writes one file
in which every case has its own section, as G-enc's drive.py does:

    .section .text.cN ; .p2align 6 ; cN_b: ; .org 0x7f+k ; int3
    cN_s: <text> ; cN_e: ; .org 0x100 ; cN_f: ; int3

plus a section `.text.far` with `farL` and `ext` (a GOT slot through `ext@GOTPCREL`). Lines the
assembler rejects are mapped back to their case, which is marked rejected (with the message) and
dropped, and the file is assembled again until it assembles; the same for the linker (GNU ld,
-Ttext=0x400000, --no-relax). The bytes of a case are [cN_s, cN_e) of the linked file.

Assemblers: GNU as 2.42 (`as --64 -mrelax-relocations=no`) and LLVM MC 23.1.1 (the clang of the
Lean toolchain, `clang -c -x assembler`, integrated assembler, `-mrelax-relocations=no`).
"""
import json
import os
import re
import struct
import subprocess
import sys
from multiprocessing import Pool

CHUNK = 4000
CLANG = os.environ.get("GPARSE_CLANG", os.path.expanduser(
    "~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang"))


def sh(args, **kw):
    return subprocess.run(args, capture_output=True, text=True, **kw)


def build(cases, alive):
    lines, owner = [], []
    for c in cases:
        if c["id"] not in alive:
            continue
        n, k = c["id"], c["k"]
        body = [f'.section .text.c{n},"ax",@progbits', ".p2align 6", f"c{n}_b:",
                f".org {0x7f + k}", "int3", f"c{n}_s:", None, f"c{n}_e:", ".org 0x100",
                f"c{n}_f:", "int3"]
        for l in body:
            if l is None:
                lines.append(c["text"])
            else:
                lines.append(l if l.endswith(":") else "  " + l)
            owner.append(n)
    tail = ['.section .text.far,"ax",@progbits', ".p2align 12", ".globl farL", "farL:", "int3",
            ".globl ext", "ext:", "int3"]
    for l in tail:
        lines.append(l)
        owner.append(None)
    return "\n".join(lines) + "\n", owner


def assemble(asm, src, s, obj):
    open(s, "w").write(src)
    if asm == "gnu":
        r = sh(["as", "--64", "-mrelax-relocations=no", s, "-o", obj])
        pat = r"^(?:.*?):(\d+): (Error|Warning): (.*)$"
    else:
        r = sh([CLANG, "-c", "-x", "assembler", "--target=x86_64-unknown-linux-gnu",
                "-Wa,-mrelax-relocations=no", s, "-o", obj])
        pat = r"^(?:.*?):(\d+):\d+: (error|warning): (.*)$"
    errs, warns = {}, {}
    for l in r.stderr.splitlines():
        m = re.match(pat, l)
        if m:
            (errs if m.group(2).lower() == "error" else warns).setdefault(int(m.group(1)), []).append(m.group(3))
    return r.returncode == 0 and os.path.exists(obj), errs, warns, r.stderr


def link(obj, elf):
    r = sh(["ld", "-m", "elf_x86_64", "--no-relax", "-static", "-Ttext=0x400000", "-e", "0x400000",
            "-o", elf, obj])
    bad = set(int(x) for x in re.findall(r"\.text\.c(\d+)", r.stderr))
    return r.returncode == 0, bad, r.stderr


def section(elf, name):
    for l in sh(["objdump", "-h", elf]).stdout.splitlines():
        f = l.split()
        if len(f) > 3 and f[1] == name:
            data = subprocess.run(["objcopy", "-O", "binary", f"--only-section={name}", elf,
                                   "/dev/stdout"], capture_output=True, check=True).stdout
            return int(f[3], 16), data
    return None, b""


def job(arg):
    out, asm, ch, cases = arg
    tmp = os.path.join(out, "tmp", f"{asm}{ch}")
    os.makedirs(tmp, exist_ok=True)
    s, obj, elf = (os.path.join(tmp, x) for x in ("t.s", "t.o", "t.elf"))
    alive = {c["id"] for c in cases}
    res, warn_of = {}, {}
    for it in range(80):
        src, owner = build(cases, alive)
        if os.path.exists(obj):
            os.remove(obj)
        ok, errs, warns, raw = assemble(asm, src, s, obj)
        for ln, ms in warns.items():
            if 1 <= ln <= len(owner) and owner[ln - 1] is not None:
                warn_of.setdefault(owner[ln - 1], []).extend(ms)
        if not ok:
            bad = {owner[ln - 1] for ln in errs if 1 <= ln <= len(owner) and owner[ln - 1] is not None}
            if not bad:
                raise SystemExit(f"{asm}/{ch}: unattributed assembler failure:\n{raw[-3000:]}")
            for n in bad:
                msgs = [m for ln, ms in errs.items() if 1 <= ln <= len(owner) and owner[ln - 1] == n for m in ms]
                res[n] = {"id": n, "ok": False, "msg": "asm: " + "; ".join(dict.fromkeys(msgs))}
                alive.discard(n)
                warn_of.pop(n, None)
            continue
        lok, lbad, lraw = link(obj, elf)
        if not lok:
            lbad &= alive
            if not lbad:
                raise SystemExit(f"{asm}/{ch}: unattributed link failure:\n{lraw[-3000:]}")
            for n in lbad:
                # the object's path is dropped from the message, so that runs reproduce byte for byte
                res[n] = {"id": n, "ok": False, "msg": "link: " + " ".join(
                    l.split(": ", 1)[-1].replace(obj, "t.o") for l in lraw.splitlines()
                    if f".text.c{n}+" in l)[:300]}
                alive.discard(n)
                warn_of.pop(n, None)
            continue
        break
    else:
        raise SystemExit(f"{asm}/{ch}: did not converge")
    syms = {}
    for l in sh(["nm", elf]).stdout.splitlines():
        f = l.split()
        if len(f) == 3:
            syms[f[2]] = int(f[0], 16)
    vma, text = section(elf, ".text")
    got_vma, got = section(elf, ".got")
    slot = 0
    if got_vma is not None:
        for i in range(0, len(got), 8):
            if struct.unpack_from("<Q", got, i)[0] == syms["ext"]:
                slot = got_vma + i
    for n in alive:
        a, e = syms[f"c{n}_s"], syms[f"c{n}_e"]
        res[n] = {"id": n, "ok": True, "s": a, "bytes": text[a - vma:e - vma].hex(),
                  "warn": "; ".join(dict.fromkeys(warn_of.get(n, [])))}
    json.dump({"syms": syms, "got": slot, "cases": [res[c["id"]] for c in cases]},
              open(os.path.join(out, f"res_{asm}_{ch}.json"), "w"), sort_keys=True)
    for x in (s, obj, elf):
        if os.path.exists(x):
            os.remove(x)
    nrej = sum(1 for v in res.values() if not v["ok"])
    return f"{asm}/{ch}: {len(alive)} assembled, {nrej} rejected ({it + 1} passes)"


def main():
    out = sys.argv[1]
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    cases = [json.loads(l) for l in open(os.path.join(out, "cases.jsonl")) if l.strip()]
    chunks = [cases[i:i + CHUNK] for i in range(0, len(cases), CHUNK)]
    args = [(out, asm, ch, cs) for ch, cs in enumerate(chunks) for asm in ("gnu", "llvm")]
    with Pool(jobs) as p:
        for msg in p.imap(job, args):
            print(msg, flush=True)
    open(os.path.join(out, "nchunks"), "w").write(f"{len(chunks)}\n")


if __name__ == "__main__":
    main()
