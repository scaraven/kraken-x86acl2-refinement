"""Compare, for each E13b case, this CPU (sse_mem_hw), Kraken (executed `Instr.interp`) and the
x86isa model (`runModel 1`), all from the same start state (EmitMem.lean, sse_mem_hw.c).

Expected classes:
  agree     CPU, Kraken and the model give the same zmm0..zmm15 and buffer bytes.
  gp-I9     the CPU raises #GP (SIGSEGV, si_code 128) and Kraken's step is `gp_unaligned`
            (`False` in `Effects.All`, so the refinement asks nothing of it), while the model
            completes the access: the model's missing #GP for misaligned movaps/movdqa (I-9).
Anything else is a failure. As a check on the comparison itself, Kraken's result must equal the
restated effect (load: the low 16 bytes of xmm become the 16 buffer bytes at `off`, all else
unchanged; store: those 16 buffer bytes become the low 16 bytes of xmm, all else unchanged).
Usage: check_mem.py cases.tsv results.txt [--mutate]; with --mutate the restated load also
clears bytes 16-63 of the destination (the VEX.128 behaviour) and the restated store leaves the
buffer unchanged (a dropped store), a self-test that must fail on every successful case.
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

cases = {}
for l in open(sys.argv[1]):
    name, hx, off, kr, md = l.rstrip('\n').split('\t')
    cases[name] = (hx, int(off), parse(kr.split()), parse(md.split()))
mutate = '--mutate' in sys.argv
counts = {'agree': 0, 'gp-I9': 0, 'FAIL': 0}
for l in open(sys.argv[2]):
    f = l.split()
    name = f[0]
    hx, off, kr, md = cases.pop(name)
    cpu = parse(f[1:])
    mn, dr, xr = name.split('-')[:3]
    x = int(xr[1:])
    aligned = off % 16 == 0
    if kr[0] == 'ok':
        z, b = zinit(), bytearray(binit())
        if dr == 'ld':
            z[x] = b[off:off + 16] + (bytes(48) if mutate else z[x][16:])
        elif not mutate:
            b[off:off + 16] = z[x][:16]
        assert (kr[1], kr[2]) == (z, bytes(b)) or mutate, f"{name}: Kraken is not the restated effect"
        good = (kr[1], kr[2]) == (z, bytes(b)) and cpu == kr and md == kr
        cls = 'agree' if good else 'FAIL'
    else:
        good = (kr[1] == 'gp_unaligned' and mn in ('movaps', 'movdqa') and not aligned
                and cpu == ('fault', 'SIGSEGV code=128') and md[0] == 'ok')
        cls = 'gp-I9' if good else 'FAIL'
    counts[cls] += 1
    print(f"{name:32} {hx:14} {cls}")
print(f"{counts['agree']} agree, {counts['gp-I9']} gp-I9 (CPU #GP, Kraken False, model completes), "
      f"{counts['FAIL']} FAIL, {len(cases)} not run")
sys.exit(1 if counts['FAIL'] or cases else 0)
