"""Compare, for each case of EmitVec.lean, this CPU (sse_any_hw.c), Kraken (executed
`Instr.interp`) and the x86isa model (`runModel 1`), all from the same start state.

Classes:
  agree   CPU, Kraken and the model give the same zmm0..zmm15, buffer bytes and the eight GPRs.
  gp-I9   the CPU raises #GP (SIGSEGV, si_code 128) and Kraken's step is `gp_unaligned` (`False`
          in `Effects.All`, nothing asked of the model), while the model completes the access:
          the model's missing alignment check (I-9). Only movaps/movdqa/paddd/pshufd at offset 4.
Anything else is FAIL. As a check that the address is the intended one, for the moves the
restated effect must equal Kraken's result: a load sets the destination's low 16 (xmm) or 32
(ymm) bytes to the buffer bytes at `off` (VEX: clears the rest up to 64; legacy: keeps it), a store
writes the source's low 16 bytes to the buffer at `off`. With --mutate the restated address is
`off + 4`: every successful move case must then FAIL (self-test).
Usage: check_vec.py cases.tsv results.txt [--mutate]
"""
import sys

ZI = [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]
BI = bytes((j * 13 + 5) & 0xff for j in range(64))
REG = {'movups-ld': 9, 'movaps-ld': 3, 'movdqu-ld': 9, 'movdqa-ld': 3, 'movups-st': 3,
       'movaps-st': 9, 'movdqu-st': 3, 'movdqa-st': 9, 'vmovups-ldx': 9, 'vmovdqu-ldx': 3,
       'vmovups-ldy': 3, 'vmovdqu-ldy': 9, 'vmovups-stx': 9, 'vmovdqu-stx': 3}

def restate(form, off, regs, buf):
    if form not in REG:
        return None
    x = REG[form]
    z, b = [bytearray(r) for r in ZI], bytearray(BI)
    if '-st' in form:
        b[off:off + 16] = z[x][:16]
    else:
        n = 32 if form.endswith('ldy') else 16
        z[x][:n] = b[off:off + n]
        if form.startswith('v'):
            z[x][n:] = bytes(64 - n)
    return [bytes(r) for r in z] == regs and bytes(b) == buf

mutate = '--mutate' in sys.argv
cases = {}
for l in open(sys.argv[1]):
    name, hx, off, kr, md = l.rstrip('\n').split('\t')
    cases[name] = (hx, int(off), kr, md)
counts = {'agree': 0, 'gp-I9': 0, 'FAIL': 0}
restated = 0
for l in open(sys.argv[2]):
    name, cpu = l.rstrip('\n').split(' ', 1)
    hx, off, kr, md = cases.pop(name)
    form = name.rsplit('-', 2)[0]
    cls = 'FAIL'
    if cpu == kr == md and kr.startswith('ok'):
        f = kr.split()
        r = restate(form, off + (4 if mutate else 0), [bytes.fromhex(t) for t in f[1:17]],
                    bytes.fromhex(f[17]))
        if r is None or r:
            cls = 'agree'
            restated += r is not None
    elif (cpu == 'fault SIGSEGV code=128' and kr == 'fault gp_unaligned' and md.startswith('ok')
          and off % 16 and form.split('-')[0] in ('movaps', 'movdqa', 'paddd', 'pshufd')):
        cls = 'gp-I9'
    counts[cls] += 1
    print(f"{name:26} {hx:24} {cls}")
assert not cases, f"cases without a CPU result: {sorted(cases)}"
print(f"# {counts} (moves also checked against the restated effect: {restated})")
sys.exit(1 if counts['FAIL'] else 0)
