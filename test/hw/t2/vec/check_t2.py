"""Compare, for each case of EmitT2.lean, this CPU (test/hw/s7/vec/sse_any_hw.c), Kraken (executed
`Instr.interp`) and the x86isa model (`runModel 1`), all from the same start state.

Classes:
  agree   CPU, Kraken and the model give the same zmm0..zmm15, buffer bytes and the eight GPRs,
          and that result equals the effect restated below (every case has a restatement).
  gp-I9   an aligned move (`vmovaps`/`vmovdqa`) whose address is not a multiple of its width (16
          for xmm, 32 for ymm): the CPU raises #GP (SIGSEGV, si_code 128), Kraken's step is
          `gp_unaligned` (`False` in `Effects.All`, nothing asked of the model), the model
          completes the access (its alignment check needs rflags.AC, issue I-9).
  I-7     an aligned ymm store at an aligned address: CPU = Kraken = the restated effect, while
          the model writes the low 16 bytes and 16 zero bytes (issue I-7, the model before stage
          P4's fix of round 4; the fixed model gives agree, so the class should now be empty).
Anything else is FAIL. Restated effects: a load sets the destination's low 16 (xmm) or 32 (ymm)
bytes to the buffer bytes at `off` and clears the rest up to 64; a store writes the source's low
16 (32) bytes to the buffer at `off`; a register move copies the source's low 16 (32) bytes and
clears the rest; `shlx`/`shrx`/`sarx`/`rorx` write the shifted/rotated 8 (4) buffer bytes at `off`
(count masked to 6 (5) bits; 32-bit results zero-extended) to the destination. With --mutate the
restated address is `off + 4` and the register-move source the next register: every successful
case whose expectation changes must then FAIL (self-test).
Usage: check_t2.py cases.tsv results.txt [--mutate]
"""
import sys

ZI = [bytes((k * 53 + j * 7 + 1) & 0xff for j in range(64)) for k in range(16)]
BI = bytes((j * 13 + 5) & 0xff for j in range(64))
GN = ['rsi', 'rdi', 'r12', 'rcx', 'r13', 'rdx', 'r8', 'r9']
MOVREG = {'vmovaps-ldx': 9, 'vmovdqa-ldx': 3, 'vmovaps-ldy': 3, 'vmovdqa-ldy': 9,
          'vmovaps-stx': 9, 'vmovdqa-stx': 3, 'vmovaps-sty': 9, 'vmovdqa-sty': 3}
# form: (op, width, dst, count register or immediate)
BMI = {'shlx64': ('shl', 64, 'rdi', 'rdx'), 'shrx64': ('shr', 64, 'r12', 'r8'),
       'sarx64': ('sar', 64, 'rsi', 'rcx'), 'shlx32': ('shl', 32, 'r8', 'r8'),
       'shrx32': ('shr', 32, 'rdi', 'rdx'), 'sarx32': ('sar', 32, 'rdx', 'rcx'),
       'rorx64i0': ('ror', 64, 'rdi', 0), 'rorx64i37': ('ror', 64, 'r9', 37),
       'rorx64i200': ('ror', 64, 'rsi', 200), 'rorx32i1': ('ror', 32, 'r12', 1),
       'rorx32i31': ('ror', 32, 'rdi', 31), 'rorx32i45': ('ror', 32, 'r13', 45)}

def gprs0(off):
    b = 0x10000 + off
    return {'rsi': b, 'rdi': b + 8, 'r12': b - 0x20, 'rcx': 2, 'r13': b, 'rdx': b - 0x1000,
            'r8': b - 0x10, 'r9': b}

def restate(name, form, off, aoff, mutate):
    z, b, g = [bytearray(r) for r in ZI], bytearray(BI), gprs0(off)
    if '-rr' in name:  # vmovaps-rrx-D-S-...
        parts = name.split('-')
        d, s = int(parts[2]), int(parts[3])
        if mutate:
            s = (s + 1) % 16
        n = 32 if parts[1] == 'rry' else 16
        z[d] = bytearray(ZI[s][:n] + bytes(64 - n))
    elif form in MOVREG:
        x = MOVREG[form]
        n = 32 if form[-1] == 'y' else 16
        if '-st' in form:
            b[aoff:aoff + n] = z[x][:n]
        else:
            z[x] = bytearray(b[aoff:aoff + n] + bytes(64 - n))
    elif form in BMI:
        op, w, dst, c = BMI[form]
        nb = w // 8
        v = int.from_bytes(b[aoff:aoff + nb], 'little')
        m = w - 1
        cnt = (g[c] if isinstance(c, str) else c) & m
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
    form = name.split('-rr')[0] if '-rr' in name else name.rsplit('-', 2)[0]
    width = 32 if (form.endswith('y') or '-rry' in name) else 16
    aligned_move = form.split('-')[0] in ('vmovaps', 'vmovdqa')
    exp = restate(name, form, off, off + (4 if mutate else 0), mutate)
    def matches(res):
        f = res.split()
        got = ([bytes.fromhex(t) for t in f[1:17]], bytes.fromhex(f[17]),
               [int(t, 16) for t in f[18:26]])
        return exp is not None and got == exp
    cls = 'FAIL'
    if cpu == kr == md and kr.startswith('ok') and matches(kr):
        cls = 'agree'
    elif (cpu == 'fault SIGSEGV code=128' and kr == 'fault gp_unaligned' and md.startswith('ok')
          and aligned_move and '-rr' not in name and off % width):
        cls = 'gp-I9'
    elif (form.endswith('sty') and cpu == kr and kr.startswith('ok') and md.startswith('ok')
          and md != kr and matches(kr) and off % 32 == 0):
        mb = bytes.fromhex(md.split()[17])
        if mb[off + 16:off + 32] == bytes(16) and mb[:off + 16] == bytes.fromhex(kr.split()[17])[:off + 16]:
            cls = 'I-7'
    counts[cls] += 1
    print(f"{name:28} {hx:28} {cls}")
assert not cases, f"cases without a CPU result: {sorted(cases)}"
print(f"# {counts}")
sys.exit(1 if counts['FAIL'] else 0)
