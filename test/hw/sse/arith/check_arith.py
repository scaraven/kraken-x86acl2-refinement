"""Compare sse_hw's readback (this CPU) with Kraken's executed result for `paddd` and `pshufd`
between xmm registers (EmitArith.lean). Kraken's result must also equal the restated effect,
computed here independently: the destination's low 16 bytes are, for `paddd`, the lane-wise sums
modulo 2^32 of the destination's and the source's 32-bit lanes and, for `pshufd`, the source's
dword `(imm >> 2i) & 3` in dword i; bytes 16-63 of the destination and every other register are
unchanged (legacy SSE keeps the upper bits).
Usage: check_arith.py cases.tsv results.txt [--mutate]; with --mutate the expectation clears the
destination's bytes 16-63 (VEX behaviour) and, for `pshufd`, reads the selector bits in the
opposite order: a self-test that must fail on every case."""
import sys

def initial():
    return [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]

def dw(x, i):
    return int.from_bytes(x[4 * i:4 * i + 4], 'little')

def padd(x, y):
    return b''.join(((dw(x, i) + dw(y, i)) & 0xffffffff).to_bytes(4, 'little') for i in range(4))

def shuf(x, imm, rev=False):
    sel = [(imm >> (2 * (3 - i if rev else i))) & 3 for i in range(4)]
    return b''.join(dw(x, s).to_bytes(4, 'little') for s in sel)

cases = {}
for l in open(sys.argv[1]):
    f = l.split()
    name, hx, a, b, ib = f[:5]
    kr = [bytes.fromhex(x) for x in f[5:]]
    assert len(kr) == 16, name
    cases[name] = (hx, int(a), int(b), int(ib), kr)
ok = bad = 0
width = None
mutate = '--mutate' in sys.argv
for l in open(sys.argv[2]):
    f = l.split()
    name, regs = f[0], [bytes.fromhex(x) for x in f[1:]]
    hx, a, b, ib, kr = cases.pop(name)
    width = len(regs[0])
    spec = initial()
    low = padd(spec[a], spec[b]) if name.startswith('paddd') else shuf(spec[b], ib)
    spec[a] = low + spec[a][16:]
    assert kr == spec, f"{name}: Kraken's executed result is not the restated effect"
    exp = [r[:width] for r in kr]
    if mutate:
        old = initial()
        low = padd(old[a], old[b]) if name.startswith('paddd') else shuf(old[b], ib, rev=True)
        exp[a] = (low + bytes(48))[:width]
    if regs == exp:
        ok += 1
        print(f"{name:20} {hx:14} agree")
    else:
        bad += 1
        print(f"{name:20} {hx:14} DIFFER")
print(f"{ok} agree, {bad} differ, {len(cases)} not run; CPU vs Kraken on bytes 0-{(width or 0) - 1}"
      " of zmm0-15")
sys.exit(1 if bad or cases else 0)
