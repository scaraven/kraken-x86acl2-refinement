"""Compare sse_hw's readback (this CPU) with Kraken's executed result for `vpaddd` (EmitPadd.lean).
Kraken's result must also equal the restated effect, computed here independently: the
destination's low w bytes (16 for -x, 32 for -y) are the lane-wise sums modulo 2^32 of the two
sources' 32-bit lanes, bytes w-63 are zero, every other register is unchanged.
Usage: check_padd.py cases.tsv results.txt [--mutate]; with --mutate the expectation keeps the
destination's bytes from w up (no clearing), a self-test that must fail on every case."""
import sys

def initial():
    return [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]

def padd(x, y, w):
    out = b''
    for j in range(0, w, 4):
        s = (int.from_bytes(x[j:j+4], 'little') + int.from_bytes(y[j:j+4], 'little')) & 0xffffffff
        out += s.to_bytes(4, 'little')
    return out

cases = {}
for l in open(sys.argv[1]):
    f = l.split()
    name, hx, a, b, c = f[:5]
    kr = [bytes.fromhex(x) for x in f[5:]]
    assert len(kr) == 16, name
    cases[name] = (hx, int(a), int(b), int(c), kr)
ok = bad = 0
width = None
mutate = '--mutate' in sys.argv
for l in open(sys.argv[2]):
    f = l.split()
    name, regs = f[0], [bytes.fromhex(x) for x in f[1:]]
    hx, a, b, c, kr = cases.pop(name)
    w = 16 if '-x' in name else 32
    width = len(regs[0])
    spec = initial()
    spec[a] = padd(spec[b], spec[c], w) + bytes(64 - w)
    assert kr == spec, f"{name}: Kraken's executed result is not the restated effect"
    exp = [r[:width] for r in kr]
    if mutate:
        old = initial()
        exp[a] = (padd(old[b], old[c], w) + old[a][w:])[:width]
    if regs == exp:
        ok += 1
        print(f"{name:28} {hx:12} agree")
    else:
        bad += 1
        print(f"{name:28} {hx:12} DIFFER")
print(f"{ok} agree, {bad} differ, {len(cases)} not run; CPU vs Kraken on bytes 0-{(width or 0) - 1}"
      " of zmm0-15")
sys.exit(1 if bad or cases else 0)
