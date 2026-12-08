#!/usr/bin/env python3
"""Gate G-enc driver: assemble the generated cases with GNU as and LLVM MC, link, extract.

Usage: drive.py WORKDIR SEED N [x]
  WORKDIR: the Lake project made by setup.sh (exe `genc` built); results go to WORKDIR/out.
  x: mode `x` (SSE/VEX/mulx cases against the extended encoder, `genc genx`/`checkx`); results
  go to WORKDIR/outx.

For each (assembler, printer) in {gnu, llvm} x {att, intel, ref} it writes one assembly file
in which every case has its own section:

    .section .text.cN ; .p2align 6 ; cN_b: ; .org 0x7f+k ; int3
    cN_s: <instruction text> ; cN_e: ; .org 0x100 ; cN_f: ; int3

and a section `.text.far` with `farL` and `ext` (a GOTPCREL target). Lines the assembler
rejects are mapped back to their case, those cases are marked rejected and dropped, and the
file is assembled again until it assembles; the same for the linker (GNU ld, -Ttext=0x400000,
--no-relax, so `ext@GOTPCREL` gets a real GOT slot). Then each case's bytes are [cN_s, cN_e).
Output: WORKDIR/out/res_<asm>_<printer>.json, read by `genc check`.
"""
import json, os, re, struct, subprocess, sys

W, SEED, N = sys.argv[1], sys.argv[2], sys.argv[3]
MODE = sys.argv[4] if len(sys.argv) > 4 else ""
if MODE not in ("", "x"):
    raise SystemExit(f"unknown mode {MODE!r}")
OUT = os.path.join(W, "out" + MODE)
os.makedirs(OUT, exist_ok=True)
HERE = os.path.dirname(os.path.abspath(__file__))
RUSTC_AS = os.path.join(HERE, "rustc_as.sh")


def sh(args, **kw):
    return subprocess.run(args, capture_output=True, text=True, **kw)


r = sh(["lake", "env", ".lake/build/bin/genc", "gen" + MODE, SEED, N, OUT], cwd=W, timeout=3600)
if r.returncode:
    raise SystemExit(r.stderr)
cases = json.load(open(os.path.join(OUT, "cases.json")))


def build(printer, syntax, alive):
    lines, owner = [], []
    if syntax == "intel":
        lines.append(".intel_syntax noprefix"); owner.append(None)
    for c in cases:
        if c["id"] not in alive:
            continue
        text = c[printer]
        n, k = c["id"], c["k"]
        body = [f'.section .text.c{n},"ax",@progbits', ".p2align 6", f"c{n}_b:",
                f".org {0x7f + k}", "int3", f"c{n}_s:", text, f"c{n}_e:", ".org 0x100",
                f"c{n}_f:", "int3"]
        for l in body:
            lines.append(l if l.endswith(":") else "  " + l); owner.append(n)
    tail = ['.section .text.far,"ax",@progbits', ".p2align 12", ".globl farL", "farL:", "int3",
            ".globl ext", "ext:", "int3"]
    for l in tail:
        lines.append(l); owner.append(None)
    return "\n".join(lines) + "\n", owner


def assemble(asm, syntax, src, obj):
    s = os.path.join(OUT, "t.s")
    open(s, "w").write(src)
    if asm == "gnu":
        r = sh(["as", "--64", "-mrelax-relocations=no", s, "-o", obj])
        errs, warns = {}, {}
        for l in r.stderr.splitlines():
            m = re.match(r"^.*?t\.s:(\d+): (Error|Warning): (.*)$", l)
            if m:
                (errs if m.group(2) == "Error" else warns).setdefault(int(m.group(1)), []).append(m.group(3))
        return r.returncode == 0, errs, warns, r.stderr
    r = sh([RUSTC_AS, s, obj, syntax])
    errs, warns = {}, {}
    src_lines = src.split("\n")
    kind, msg = None, None
    blk = r.stderr.splitlines()
    for i, l in enumerate(blk):
        m = re.match(r"^(error|warning): (.*)$", l)
        if m:
            kind, msg = m.group(1), m.group(2)
        m = re.match(r"^\s*--> <inline asm>:(\d+):\d+", l)
        if m and kind:
            ln = int(m.group(1))
            # rustc numbers the lines of its own wrapper; find our line by its echoed text.
            echo = next((x.split("|", 1)[1] for x in blk[i + 1:i + 4] if re.match(rf"^{ln} \|", x)), None)
            e = (echo or "").strip()
            e = e[3:] if e.startswith("...") else e
            e = e[:-3] if e.endswith("...") else e
            for off in (0, 1, 2, -1):
                j = ln - off
                if 1 <= j <= len(src_lines) and (echo is None or e in src_lines[j - 1]):
                    (errs if kind == "error" else warns).setdefault(j, []).append(msg)
                    break
            kind = None
    ok = r.returncode == 0 and os.path.exists(obj)
    return ok, errs, warns, r.stderr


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


def variant(asm, printer):
    syntax = "intel" if printer == "intel" else "att"
    alive = {c["id"] for c in cases if c[printer] is not None}
    res = {c["id"]: {"id": c["id"], "ok": False, "msg": "no text (reference printer)"}
           for c in cases if c[printer] is None}
    warn_of = {}
    obj, elf = os.path.join(OUT, "t.o"), os.path.join(OUT, f"{asm}_{printer}.elf")
    for _ in range(30):
        src, owner = build(printer, syntax, alive)
        if os.path.exists(obj):
            os.remove(obj)
        ok, errs, warns, raw = assemble(asm, syntax, src, obj)
        for ln, ms in warns.items():
            if 1 <= ln <= len(owner) and owner[ln - 1] is not None:
                warn_of.setdefault(owner[ln - 1], []).extend(ms)
        if not ok:
            bad = {owner[ln - 1] for ln in errs if 1 <= ln <= len(owner) and owner[ln - 1] is not None}
            if not bad:
                raise SystemExit(f"{asm}/{printer}: unattributed assembler failure:\n{raw[-3000:]}")
            for n in bad:
                msgs = [m for ln, ms in errs.items() if owner[ln - 1] == n for m in ms]
                res[n] = {"id": n, "ok": False, "msg": "asm: " + "; ".join(msgs)}
                alive.discard(n)
            continue
        lok, lbad, lraw = link(obj, elf)
        if not lok:
            if not lbad:
                raise SystemExit(f"{asm}/{printer}: unattributed link failure:\n{lraw[-3000:]}")
            for n in lbad:
                res[n] = {"id": n, "ok": False, "msg": "link: " + " ".join(
                    l.split(": ", 1)[-1] for l in lraw.splitlines() if f".text.c{n}+" in l)[:300]}
                alive.discard(n)
            continue
        break
    else:
        raise SystemExit(f"{asm}/{printer}: did not converge")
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
        s, e = syms[f"c{n}_s"], syms[f"c{n}_e"]
        res[n] = {"id": n, "ok": True, "s": s, "bytes": text[s - vma:e - vma].hex(),
                  "warn": "; ".join(warn_of.get(n, []))}
    json.dump({"syms": syms, "got": slot, "cases": list(res.values())},
              open(os.path.join(OUT, f"res_{asm}_{printer}.json"), "w"))
    nrej = sum(1 for v in res.values() if not v["ok"])
    print(f"{asm}/{printer}: {len(alive)} assembled, {nrej} rejected or no text")


for asm in ("gnu", "llvm"):
    for printer in ("att", "intel", "ref"):
        variant(asm, printer)
r = sh(["lake", "env", ".lake/build/bin/genc", "check" + MODE, SEED, N, OUT], cwd=W, timeout=3600)
open(os.path.join(OUT, "check.txt"), "w").write(r.stdout)
if r.returncode:
    raise SystemExit(r.stderr)
print(r.stdout[:2000])
