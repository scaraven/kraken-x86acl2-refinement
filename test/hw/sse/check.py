"""Compare sse_hw's readback with the effect `sseMov_instrEffect` states (Kraken's effect, and
the model's by `instrSim_sseMovRR`): the low 16 bytes of ymm[dst] become the low 16 bytes of
ymm[src] before the step; every other byte of every register is unchanged (the model and Kraken
keep bits 128-511; the CPU keeps bits 128-255 under a legacy SSE instruction, the only ones this
check sees). Usage: check.py cases.tsv results.txt [--mutate]; with --mutate the expectation
clears bytes 16-31 of the destination (the VEX.128 behaviour), a self-test that must fail."""
import sys

def initial():
    return [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(32)) for k in range(16)]

cases = {}
for l in open(sys.argv[1]):
    name, hx, d, s = l.split()
    cases[name] = (hx, int(d), int(s))
ok = bad = 0
for l in open(sys.argv[2]):
    f = l.split()
    name, regs = f[0], [bytes.fromhex(x) for x in f[1:]]
    hx, d, s = cases.pop(name)
    exp = initial()
    exp[d] = exp[s][:16] + (bytes(16) if '--mutate' in sys.argv else exp[d][16:])
    if regs == exp:
        ok += 1
        print(f"{name:20} {hx:10} agree")
    else:
        bad += 1
        print(f"{name:20} {hx:10} DIFFER")
print(f"{ok} agree, {bad} differ, {len(cases)} not run")
sys.exit(1 if bad or cases else 0)
