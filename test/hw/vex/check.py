"""Compare sse_hw's readback (this CPU) with Kraken's result for the same start registers, which
Emit.lean computes by executing `Instr.interp` (columns 6-21 of cases.tsv: zmm0..zmm15 after the
step). The model agrees with Kraken on these forms by `instrSim_vexMovRR` and
`instrSim_vzeroupper`; it is not executed here. The CPU reports 64 bytes per register on
AVX-512F hardware (all of bits 0-511 compared) and 32 bytes otherwise. As a check on the
comparison itself, Kraken's result must also equal the restated effect: for a move of w bytes the
destination becomes the source's low w bytes followed by zeros up to byte 63 (VEX clears the rest
of the zmm register), every other register unchanged; for vzeroupper (w = 0) bytes 16-63 of
zmm0-15 become zero.
Usage: check.py cases.tsv results.txt [--mutate]; with --mutate the expectation keeps the
destination's bytes from w up (the legacy-SSE behaviour; for vzeroupper, nothing cleared), a
self-test that must fail on every case."""
import sys

def initial():
    return [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]

cases = {}
for l in open(sys.argv[1]):
    f = l.split()
    name, hx, d, s, w = f[:5]
    kr = [bytes.fromhex(x) for x in f[5:]]
    assert len(kr) == 16, name
    cases[name] = (hx, int(d), int(s), int(w), kr)
ok = bad = 0
width = None
mutate = '--mutate' in sys.argv
for l in open(sys.argv[2]):
    f = l.split()
    name, regs = f[0], [bytes.fromhex(x) for x in f[1:]]
    hx, d, s, w, kr = cases.pop(name)
    width = len(regs[0])
    spec = initial()
    if w:
        spec[d] = spec[s][:w] + bytes(64 - w)
    else:
        spec = [r[:16] + bytes(48) for r in spec]
    assert kr == spec, f"{name}: Kraken's executed result is not the restated effect"
    exp = [r[:width] for r in kr]
    if mutate:
        old = initial()
        if w:
            exp[d] = (old[s][:w] + old[d][w:])[:width]
        else:
            exp = [r[:width] for r in old]
    if regs == exp:
        ok += 1
        print(f"{name:24} {hx:12} agree")
    else:
        bad += 1
        print(f"{name:24} {hx:12} DIFFER")
print(f"{ok} agree, {bad} differ, {len(cases)} not run; CPU vs Kraken on bytes 0-{(width or 0) - 1}"
      " of zmm0-15")
sys.exit(1 if bad or cases else 0)
