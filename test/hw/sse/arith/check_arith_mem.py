"""Compare, for each E14 memory case (EmitArithMem.lean), this CPU (sse_mem_hw), Kraken (executed
`Instr.interp`) and the x86isa model (`runModel 1`), all from the same start state.

Expected classes:
  agree     CPU, Kraken and the model give the same zmm0..zmm15 and buffer bytes (EmitArithMem.lean
            reports the model as `ok` only if its rip is past the instruction and its rflags are
            unchanged).
  gp-I9     the CPU raises #GP (SIGSEGV, si_code 128) and Kraken's step is `gp_unaligned`
            (`False` in `Effects.All`), while the model completes the access: legacy SSE `paddd`
            and `pshufd` require a 16-byte aligned memory operand, which the model does not check
            (issue I-9).
Anything else is a failure. Kraken's result must also equal the restated effect: the low 16 bytes
of xmm[x] become, for `paddd`, the lane-wise 32-bit sums of xmm[x] and the 16 buffer bytes at
`off` and, for `pshufd`, dword `(imm >> 2i) & 3` of those 16 bytes in dword i; all else unchanged.
Usage: check_arith_mem.py cases.tsv results.txt [--mutate]; with --mutate the restated result also
clears bytes 16-63 of xmm[x] and reads pshufd's selectors in the opposite order, a self-test that
must fail on every successful case.
"""
import sys

def zinit():
    return [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]

def binit():
    return bytes((j * 13 + 5) & 0xff for j in range(64))

def dw(x, i):
    return int.from_bytes(x[4 * i:4 * i + 4], 'little')

def padd(x, y):
    return b''.join(((dw(x, i) + dw(y, i)) & 0xffffffff).to_bytes(4, 'little') for i in range(4))

def shuf(x, imm, rev=False):
    sel = [(imm >> (2 * (3 - i if rev else i))) & 3 for i in range(4)]
    return b''.join(dw(x, s).to_bytes(4, 'little') for s in sel)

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
        z, b = zinit(), binit()
        src = b[off:off + 16]
        if mn == 'paddd':
            low = padd(z[x][:16], src)
        else:
            low = shuf(src, int(mn[-2:], 16), rev=mutate)
        z[x] = low + (bytes(48) if mutate else z[x][16:])
        assert (kr[1], kr[2]) == (z, b) or mutate, f"{name}: Kraken is not the restated effect"
        good = (kr[1], kr[2]) == (z, b) and cpu == kr and md == kr
        cls = 'agree' if good else 'FAIL'
    else:
        good = (kr[1] == 'gp_unaligned' and not aligned
                and cpu == ('fault', 'SIGSEGV code=128') and md[0] == 'ok')
        cls = 'gp-I9' if good else 'FAIL'
    counts[cls] += 1
    print(f"{name:32} {hx:16} {cls}")
print(f"{counts['agree']} agree, {counts['gp-I9']} gp-I9 (CPU #GP, Kraken False, model completes), "
      f"{counts['FAIL']} FAIL, {len(cases)} not run")
sys.exit(1 if counts['FAIL'] or cases else 0)
