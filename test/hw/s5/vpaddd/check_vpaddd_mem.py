"""Compare, for each S5 `vpaddd x, x, [m]` case, this CPU (test/hw/sse/mem/sse_mem_hw.c), Kraken
(executed `Instr.interp`) and the x86isa model (`runModel 1`), from the same start state
(EmitVpadddM.lean), against the effect restated here: the destination's low 16 (xmm) or 32 (ymm)
bytes are the lane-wise 32-bit sums (mod 2^32, little-endian) of the first source's low bytes and
the buffer bytes at `off`, its bytes above are cleared, nothing else changes.

A case agrees when CPU = Kraken = the restated effect and the model = Kraken; anything else is a
failure. Usage: check_vpaddd_mem.py cases.tsv results.txt [--mutate]; with --mutate the restated
effect reads the buffer 4 bytes further on (a wrong-offset load), a self-test that must fail on
every case.
"""
import sys

def zinit():
    return [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]

def binit():
    return bytes((j * 13 + 5) & 0xff for j in range(64))

def parse(fields):
    if fields[0] == 'ok':
        regs = [bytes.fromhex(x) for x in fields[1:17]]
        assert len(regs) == 16 and all(len(r) == 64 for r in regs)
        return ('ok', regs, bytes.fromhex(fields[17]))
    return ('fault', ' '.join(fields[1:]))

def add32(a, b):
    out = bytearray()
    for i in range(0, len(a), 4):
        s = (int.from_bytes(a[i:i + 4], 'little') + int.from_bytes(b[i:i + 4], 'little')) % 2**32
        out += s.to_bytes(4, 'little')
    return bytes(out)

cases = {}
for l in open(sys.argv[1]):
    name, hx, off, kr, md = l.rstrip('\n').split('\t')
    cases[name] = (hx, int(off), parse(kr.split()), parse(md.split()))
mutate = '--mutate' in sys.argv
counts = {'agree': 0, 'FAIL': 0}
for l in open(sys.argv[2]):
    f = l.split()
    name = f[0]
    hx, off, kr, md = cases.pop(name)
    cpu = parse(f[1:])
    _, dr, vr = name.split('-')[:3]
    w = 16 if dr[0] == 'x' else 32
    x, v = int(dr[1:]), int(vr[1:])
    z, b = zinit(), binit()
    o = off + 4 if mutate else off
    z[x] = add32(z[v][:w], b[o:o + w]) + bytes(64 - w)
    exp = ('ok', z, b)
    cls = 'agree' if (kr == exp and cpu == kr and md == kr) else 'FAIL'
    counts[cls] += 1
    print(f"{name:34} {hx:20} {cls}")
print(f"{counts['agree']} agree, {counts['FAIL']} FAIL, {len(cases)} not run")
sys.exit(1 if counts['FAIL'] or cases else 0)
