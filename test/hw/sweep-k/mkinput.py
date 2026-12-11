#!/usr/bin/env python3
"""Runner input for sweep_hw.c from SweepEmit.lean's cases and assemble.py's bytes.

  python3 -I mkinput.py CASES.tsv ASM.tsv > runner.in

Encoder cases keep their name. A printer-path case (`ATT:` column) becomes `name~g` with GNU as's
bytes and/or `name~l` with LLVM MC's: one case `name~gl` when the two agree, both when they
differ, the one there is when only one assembler accepts the text, none when neither does.
Bytes in the APX encoding space (EVEX map 4: `62`, low three bits of the next byte 100b), which
GNU as 2.42 emits for SHA instructions on xmm16-31, are not run (this CPU has no APX); such a case
is written to stderr as `skip-apx`, and a text no assembler accepts as `skip-noasm`."""
import sys


def is_apx(h):
    b = bytes.fromhex(h)
    i = 0
    while i < len(b) and b[i] in (0x66, 0x67, 0xf2, 0xf3):
        i += 1
    return i + 1 < len(b) and b[i] == 0x62 and (b[i + 1] & 7) == 4


def main():
    asm = {}
    for line in open(sys.argv[2]):
        t, g, l, v = line.rstrip("\n").split("\t")
        asm[t] = (None if g == "-" else g, None if l == "-" else l, v)
    for line in open(sys.argv[1]):
        f = line.rstrip("\n").split("\t")
        if len(f) < 12:
            continue
        name, b, codesel, fl, zs, ms, gprs, pokes = f[0], f[3], f[4], f[5], f[6], f[7], f[8], f[9]
        rest = "\t".join([codesel, fl, zs, ms, gprs, pokes])
        if not b.startswith("ATT:"):
            print(f"{name}\t{b}\t{rest}")
            continue
        g, l, v = asm.get(b[4:], (None, None, "none"))
        outs = []
        if g and l and g == l:
            outs = [("gl", g)]
        else:
            if g:
                outs.append(("g", g))
            if l:
                outs.append(("l", l))
        if not outs:
            sys.stderr.write(f"skip-noasm\t{name}\t{b[4:]}\n")
        for tag, h in outs:
            if is_apx(h):
                sys.stderr.write(f"skip-apx\t{name}~{tag}\t{b[4:]}\t{h}\n")
                continue
            print(f"{name}~{tag}\t{h}\t{rest}")


if __name__ == "__main__":
    main()
