#!/usr/bin/env python3
"""Per-directive address check of leanVM's ELF witness against the ELF's instruction boundaries.

For every function that leanVM's `elf_witness.py` lays out (its `--emit-layout-json` output), and
for every Kraken directive leanVM's ingestion (`formal/elf/RustcIngest`, `cleanLines`) makes of
that function's assembly (labels, instructions, in-body `.p2align` as `.align`), compare

  * the WITNESS placement: the function's `vaddr`, then each `.instr` directive (instruction or
    `.align`) takes the next entry of `instr_sizes`, as `Elf.ElfWitness.instrSizeList` does
    (`max 1 s`; `1` past the end of the list), a label takes 0 bytes;
  * the REAL placement: walk the directives over the ELF's instructions (llvm-objdump
    boundaries) from `vaddr`: an instruction takes the next ELF instruction, which must start at
    the current address; `.align a` takes the ELF instructions that fill exactly `(-addr) mod a`
    bytes (0 bytes if the address is already aligned); a label takes 0 bytes. The walk must use
    every ELF instruction of the function and end at `vaddr + size`.

A directive DRIFTS if its witness address differs from its real address, or (for an `.instr`) its
witness size differs from its real size. Exit status 1 if any directive of any function drifts or
the real walk fails, 0 otherwise.

Usage: check-layout.py --asm SIGNATURES_X86_64_S --elf ELF --layout LAYOUT_JSON
                       [--objdump LLVM_OBJDUMP] [--detail N]
"""
import argparse
import json
import re
import subprocess
import sys


def label_of(line):
    """The label a line `name:` defines (RustcIngest `labelOf?`)."""
    t = line.strip()
    if t.endswith(":") and len(t) > 1 and all(c.isalnum() or c in "_.$" for c in t[:-1]):
        return t[:-1]
    return None


def functions(lines):
    """name -> (index, lines from `name:` to `.Lfunc_end<n>:` excluded) (RustcIngest `functions`)."""
    fns = {}
    i = 0
    while i + 1 < len(lines):
        name, begin = label_of(lines[i]), label_of(lines[i + 1])
        if name and begin and begin.startswith(".Lfunc_begin"):
            n = begin[len(".Lfunc_begin"):]
            j = i + 2
            while j < len(lines) and lines[j].strip() != f".Lfunc_end{n}:":
                j += 1
            if j == len(lines):
                raise SystemExit(f"{name}: no .Lfunc_end{n}")
            fns[name] = (int(n), lines[i:j])
            i = j
        else:
            i += 1
    return fns


def directives(index, lines):
    """The Kraken directives of a function, as RustcIngest `cleanLines` keeps them:
    [('label', name) | ('align', a) | ('instr', text)]."""
    kept = []
    for raw in lines:
        l = raw.split("#", 1)[0].strip().replace("\t", " ")
        if not l:
            continue
        if l.startswith(".") and label_of(l) is None:
            if l.startswith(".cfi_"):
                continue
            parts = l.split()
            if len(parts) == 2 and parts[0] == ".p2align" and parts[1].isdigit():
                kept.append(("align", 2 ** int(parts[1])))
                continue
            raise SystemExit(f"unexpected directive {l}")
        lab = label_of(l)
        kept.append(("label", lab) if lab else ("instr", l))
    instr_text = " ".join(t for k, t in kept if k == "instr")
    out = []
    for k, v in kept:
        if k == "label" and v.startswith(".L"):
            if v.startswith(f".LBB{index}_"):
                pass
            elif v.startswith(".Ltmp"):
                if not re.search(re.escape(v) + r"(?![A-Za-z0-9_.$])", instr_text):
                    continue
            elif v == f".Lfunc_begin{index}":
                continue
            else:
                raise SystemExit(f"unexpected local label {v}")
        out.append((k, v))
    return out


def elf_insns(objdump, elf, start, end):
    """(address, length, text) of every ELF instruction in [start, end)."""
    out = subprocess.run([objdump, "-d", f"--start-address={start:#x}", f"--stop-address={end:#x}", elf],
                         capture_output=True, text=True, check=True).stdout
    res = []
    for line in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s)+)\s*(.*)$", line)
        if m:
            res.append((int(m.group(1), 16), len(m.group(2).split()), m.group(3).strip()))
    return res


def real_layout(dirs, insns, vaddr, size):
    """[(addr, size)] per directive from the ELF instructions, or raise ValueError."""
    cur, i, res = vaddr, 0, []
    for k, v in dirs:
        if k == "label":
            res.append((cur, 0))
        elif k == "align":
            need, start = (-cur) % v, cur
            while need > 0:
                if i >= len(insns) or insns[i][0] != cur or insns[i][1] > need:
                    raise ValueError(f".align {v} at {start:#x}: no ELF instructions filling {(-start) % v} bytes")
                cur += insns[i][1]
                need -= insns[i][1]
                i += 1
            res.append((start, cur - start))
        else:
            if i >= len(insns) or insns[i][0] != cur:
                raise ValueError(f"{v!r} at {cur:#x}: no ELF instruction starts there")
            res.append((cur, insns[i][1]))
            cur += insns[i][1]
            i += 1
    if i != len(insns) or cur != vaddr + size:
        raise ValueError(f"walk ends at {cur:#x} after {i}/{len(insns)} ELF instructions, function ends at {vaddr + size:#x}")
    return res


def witness_layout(dirs, sizes, vaddr):
    """[(addr, size)] per directive as `instrSizeList` places them (`max 1 s`, `1` past the end)."""
    cur, j, res = vaddr, 0, []
    for k, _ in dirs:
        if k == "label":
            res.append((cur, 0))
        else:
            s = max(1, sizes[j]) if j < len(sizes) else 1
            j += 1
            res.append((cur, s))
            cur += s
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--asm", required=True)
    ap.add_argument("--elf", required=True)
    ap.add_argument("--layout", required=True, help="elf_witness.py --emit-layout-json output")
    ap.add_argument("--objdump", default="llvm-objdump")
    ap.add_argument("--detail", type=int, default=3, help="drifted directives to print per function")
    a = ap.parse_args()
    fns = functions(open(a.asm).read().splitlines())
    layout = json.load(open(a.layout))
    bad = 0
    for name, f in layout["funcs"].items():
        vaddr, size, sizes = f["vaddr"], f["size"], f["instr_sizes"]
        index, lines = fns[name]
        dirs = directives(index, lines)
        n_instr = sum(1 for k, _ in dirs if k != "label")
        try:
            real = real_layout(dirs, elf_insns(a.objdump, a.elf, vaddr, vaddr + size), vaddr, size)
        except ValueError as e:
            print(f"FAIL {name}: real walk: {e}")
            bad += 1
            continue
        wit = witness_layout(dirs, sizes, vaddr)
        empty = [j for j, (k, _) in enumerate(dirs) if k == "align" and real[j][1] == 0]
        drift = [j for j, (k, _) in enumerate(dirs)
                 if wit[j][0] != real[j][0] or (k != "label" and wit[j][1] != real[j][1])]
        moved = [j for j in drift if wit[j][0] != real[j][0]]
        status = "DRIFT" if drift else "OK"
        print(f"{status} {name}: {len(drift)}/{len(dirs)} directives drifted, {len(moved)} at a wrong "
              f"address ({n_instr} .instr, "
              f"{len(sizes)} witness sizes, empty .align at {empty}, {len(real)} placed from {vaddr:#x})")
        for j in drift[: a.detail]:
            k, v = dirs[j]
            print(f"    [{j}] {k} {v}: witness {wit[j][0]:#x}/{wit[j][1]}, ELF {real[j][0]:#x}/{real[j][1]}")
        if drift:
            bad += 1
    print(f"{'FAIL' if bad else 'PASS'}: {bad} of {len(layout['funcs'])} functions drift")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
