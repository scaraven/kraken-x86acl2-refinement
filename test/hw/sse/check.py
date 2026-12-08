"""Compare sse_hw's readback (this CPU) with Kraken's result for the same start registers, which
Emit.lean computes by executing `Instr.interp` (columns 5-20 of cases.tsv: zmm0..zmm15 after the
step). The model agrees with Kraken on these forms by `instrSim_sseMovRR`; it is not executed
here. The CPU reports 64 bytes per register on AVX-512F hardware (all of bits 0-511 compared)
and 32 bytes otherwise (bits 0-255 compared, the rest untested). As a check on the comparison
itself, Kraken's result must also equal the restated effect: the low 16 bytes of the destination
become the source's, every other byte unchanged. Emit.lean emits address size 64 only, though
`SseMovRR` admits any address size.
Usage: check.py cases.tsv results.txt [--mutate]; with --mutate the expectation clears bytes 16-31
of the destination (the VEX.128 behaviour), a self-test that must fail."""
import sys

def initial():
    return [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]

cases = {}
for l in open(sys.argv[1]):
    f = l.split()
    name, hx, d, s = f[:4]
    kr = [bytes.fromhex(x) for x in f[4:]]
    assert len(kr) == 16, name
    cases[name] = (hx, int(d), int(s), kr)
ok = bad = 0
width = None
for l in open(sys.argv[2]):
    f = l.split()
    name, regs = f[0], [bytes.fromhex(x) for x in f[1:]]
    hx, d, s, kr = cases.pop(name)
    width = len(regs[0])
    spec = initial()
    spec[d] = spec[s][:16] + spec[d][16:]
    assert kr == spec, f"{name}: Kraken's executed result is not the restated effect"
    exp = [r[:width] for r in kr]
    if '--mutate' in sys.argv:
        exp[d] = exp[d][:16] + bytes(16) + exp[d][32:]
    if regs == exp:
        ok += 1
        print(f"{name:20} {hx:10} agree")
    else:
        bad += 1
        print(f"{name:20} {hx:10} DIFFER")
print(f"{ok} agree, {bad} differ, {len(cases)} not run; CPU vs Kraken on bytes 0-{(width or 0) - 1}"
      " of zmm0-15")
sys.exit(1 if bad or cases else 0)
