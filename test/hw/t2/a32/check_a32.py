"""Compare, for each case of EmitA32.lean, this CPU (a32_hw.c), Kraken (executed `Instr.interp`)
and the x86isa model (`runModel 1`), all from the same start state (address registers with
garbage in their upper halves; every operand addresses 0x10000 + off at address size 32).

Classes:
  agree   CPU, Kraken and the model give the same zmm0..zmm15, buffer bytes and the eight GPRs,
          and that result equals the effect restated below (every form has a restatement).
  gp-I9   an aligned access (legacy `movaps`/`movdqa`/`paddd`/`pshufd`, VEX `vmovaps`/`vmovdqa`)
          at an address that is not a multiple of its width (16; 32 for the ymm forms): the CPU
          raises #GP (SIGSEGV, si_code 128), Kraken's step is `gp_unaligned` (`False` in
          `Effects.All`), the model completes the access (issue I-9).
  I-7     an aligned ymm store (`vmovaps`/`vmovdqa`) at an aligned address: CPU = Kraken = the
          restated effect, the model writes the low 16 bytes and 16 zero bytes (I-7; out of the
          set).
Anything else is FAIL. Restated effects (m = the buffer bytes at `off`): loads set the low 16/32
bytes (VEX: the rest up to 64 cleared; legacy: kept); stores write the source's low 16/32 bytes;
`paddd`/`vpaddd` add dword lanes mod 2^32; `pshufd 0x1b` reverses the four dwords; `mulx` is
rdx (edx) times m, high half to the first, low half to the second destination (32-bit results
zero-extended); `shlx`/`shrx`/`sarx`/`rorx` as in `test/hw/t2/vec/check_t2.py`. With --mutate the
restated address is `off + 4`: every successful case must then FAIL (self-test).
Usage: check_a32.py cases.tsv results.txt [--mutate]
"""
import sys

ZI = [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]
BI = bytes((j * 13 + 5) & 0xff for j in range(64))
GN = ['rsi', 'rdi', 'r12', 'rcx', 'r13', 'rdx', 'r8', 'r9']
M64 = (1 << 64) - 1
# form: (kind, register, bytes)
MOV = {'movups-ld': ('ldl', 9, 16), 'movaps-ld': ('ldl', 3, 16), 'movdqu-ld': ('ldl', 9, 16),
       'movdqa-ld': ('ldl', 3, 16), 'movups-st': ('st', 3, 16), 'movaps-st': ('st', 9, 16),
       'movdqu-st': ('st', 3, 16), 'movdqa-st': ('st', 9, 16),
       'vmovups-ldx': ('ldv', 9, 16), 'vmovdqu-ldx': ('ldv', 3, 16),
       'vmovups-ldy': ('ldv', 3, 32), 'vmovdqu-ldy': ('ldv', 9, 32),
       'vmovups-stx': ('st', 9, 16), 'vmovdqu-stx': ('st', 3, 16),
       'vmovaps-ldx': ('ldv', 9, 16), 'vmovdqa-ldx': ('ldv', 3, 16),
       'vmovaps-ldy': ('ldv', 3, 32), 'vmovdqa-ldy': ('ldv', 9, 32),
       'vmovaps-stx': ('st', 9, 16), 'vmovdqa-stx': ('st', 3, 16),
       'vmovaps-sty': ('st', 9, 32), 'vmovdqa-sty': ('st', 3, 32)}
BMI = {'shlx64': ('shl', 64, 'rdi', 'rdx'), 'shrx64': ('shr', 64, 'r12', 'r8'),
       'sarx64': ('sar', 64, 'rsi', 'rcx'), 'shlx32': ('shl', 32, 'r8', 'r8'),
       'shrx32': ('shr', 32, 'rdi', 'rdx'), 'sarx32': ('sar', 32, 'rdx', 'rcx'),
       'rorx64i0': ('ror', 64, 'rdi', 0), 'rorx64i37': ('ror', 64, 'r9', 37),
       'rorx64i200': ('ror', 64, 'rsi', 200), 'rorx32i1': ('ror', 32, 'r12', 1),
       'rorx32i31': ('ror', 32, 'rdi', 31), 'rorx32i45': ('ror', 32, 'r13', 45)}
ALIGNED = ('movaps', 'movdqa', 'paddd', 'pshufd', 'vmovaps', 'vmovdqa')


def gprs0(off):
    b = 0x10000 + off
    return {'rsi': 0x5a5a5a5a00000000 + b, 'rdi': b + 8, 'r12': 0xa5a5a5a500000000 + b - 0x20,
            'rcx': 0xffffffff00000002, 'r13': 0x5a5a5a5a00000000 + b, 'rdx': b - 0x1000,
            'r8': b - 0x10, 'r9': 0x12345678ffffff00}


def dwords(bs):
    return [int.from_bytes(bs[4 * i:4 * i + 4], 'little') for i in range(len(bs) // 4)]


def undw(ws):
    return b''.join(w.to_bytes(4, 'little') for w in ws)


def restate(form, off, aoff):
    z, b, g = [bytearray(r) for r in ZI], bytearray(BI), gprs0(off)
    m = bytes(b[aoff:aoff + 32])
    if form in MOV:
        kind, x, n = MOV[form]
        if kind == 'st':
            b[aoff:aoff + n] = z[x][:n]
        else:
            z[x][:n] = m[:n]
            if kind == 'ldv':
                z[x][n:] = bytes(64 - n)
    elif form == 'paddd':
        z[10][:16] = undw([(p + q) & 0xffffffff for p, q in zip(dwords(z[10][:16]), dwords(m[:16]))])
    elif form == 'pshufd':
        z[2][:16] = undw(list(reversed(dwords(m[:16]))))
    elif form in ('vpaddd-x', 'vpaddd-y'):
        d, s, n = (3, 9, 16) if form == 'vpaddd-x' else (11, 4, 32)
        z[d] = bytearray(undw([(p + q) & 0xffffffff for p, q in zip(dwords(z[s][:n]), dwords(m[:n]))])
                         + bytes(64 - n))
    elif form in ('mulx64', 'mulx32'):
        if form == 'mulx64':
            p = (g['rdx'] & M64) * int.from_bytes(m[:8], 'little')
            g['r13'] = p & M64
            g['rsi'] = p >> 64
        else:
            p = (g['rdx'] & 0xffffffff) * int.from_bytes(m[:4], 'little')
            g['rcx'] = p & 0xffffffff
            g['rdi'] = p >> 32
    elif form in BMI:
        op, w, dst, c = BMI[form]
        v = int.from_bytes(m[:w // 8], 'little')
        cnt = (g[c] if isinstance(c, str) else c) & (w - 1)
        mask = (1 << w) - 1
        if op == 'shl':
            r = (v << cnt) & mask
        elif op == 'shr':
            r = v >> cnt
        elif op == 'sar':
            sv = v - (1 << w) if v >> (w - 1) else v
            r = (sv >> cnt) & mask
        else:
            r = ((v >> cnt) | (v << (w - cnt))) & mask
        g[dst] = r
    else:
        return None
    return ([bytes(r) for r in z], bytes(b), [g[k] for k in GN])


mutate = '--mutate' in sys.argv
cases = {}
for l in open(sys.argv[1]):
    name, hx, off, kr, md = l.rstrip('\n').split('\t')
    cases[name] = (hx, int(off), kr, md)
counts = {'agree': 0, 'gp-I9': 0, 'I-7': 0, 'FAIL': 0}
for l in open(sys.argv[2]):
    name, cpu = l.rstrip('\n').split(' ', 1)
    hx, off, kr, md = cases.pop(name)
    form = name.rsplit('-', 2)[0]
    width = 32 if form.endswith('y') else 16
    exp = restate(form, off, off + (4 if mutate else 0))

    def matches(res):
        f = res.split()
        got = ([bytes.fromhex(t) for t in f[1:17]], bytes.fromhex(f[17]),
               [int(t, 16) for t in f[18:26]])
        return exp is not None and got == exp
    cls = 'FAIL'
    if cpu == kr == md and kr.startswith('ok') and matches(kr):
        cls = 'agree'
    elif (cpu == 'fault SIGSEGV code=128' and kr == 'fault gp_unaligned' and md.startswith('ok')
          and form.split('-')[0] in ALIGNED and off % width):
        cls = 'gp-I9'
    elif (form.endswith('sty') and cpu == kr and kr.startswith('ok') and md.startswith('ok')
          and md != kr and matches(kr) and off % 32 == 0):
        mb = bytes.fromhex(md.split()[17])
        if (mb[off + 16:off + 32] == bytes(16)
                and mb[:off + 16] == bytes.fromhex(kr.split()[17])[:off + 16]):
            cls = 'I-7'
    counts[cls] += 1
    print(f"{name:28} {hx:28} {cls}")
assert not cases, f"cases without a CPU result: {sorted(cases)}"
print(f"# {counts}")
sys.exit(1 if counts['FAIL'] else 0)
