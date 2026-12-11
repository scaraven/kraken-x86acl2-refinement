"""Compare, for each E15 case, this CPU (test/hw/sse/mem/sse_mem_hw.c), Kraken (executed
`Instr.interp`) and the x86isa model (`runModel 1`), all from the same start state
(EmitVexMem.lean).

Expected classes:
  agree     CPU, Kraken and the model give the same zmm0..zmm15 and buffer bytes, and Kraken's
            result is the restated effect: an xmm (ymm) load sets bytes 0-15 (0-31) of the
            destination to the buffer bytes at `off` and clears the rest of the zmm register; an
            xmm store writes the low 16 bytes of the source to the buffer at `off`.
  I-7       ymm stores only: CPU and Kraken write the low 32 bytes of the source (the restated
            effect), the model writes the low 16 bytes and then 16 zero bytes; the registers
            agree. This was the model before the I-7 fix of stage P4 (round 4); the fixed model
            gives agree, so the class should now be empty.
Anything else is a failure, as is an I-7 result on a load or an xmm store.
Usage: check_vexmem.py cases.tsv results.txt [--mutate]; with --mutate the restated load keeps
bytes 16-63 (32-63) of the destination (the legacy SSE behaviour) and the restated store leaves
the buffer unchanged (a dropped store), a self-test that must fail on every case.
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
counts = {'agree': 0, 'I-7': 0, 'FAIL': 0}
for l in open(sys.argv[2]):
    f = l.split()
    name = f[0]
    hx, off, kr, md = cases.pop(name)
    cpu = parse(f[1:])
    mn, dr, xr = name.split('-')[:3]
    w = 16 if xr[0] == 'x' else 32
    x = int(xr[1:])
    z, b = zinit(), bytearray(binit())
    if dr == 'ld':
        z[x] = b[off:off + w] + (z[x][w:] if mutate else bytes(64 - w))
    elif not mutate:
        b[off:off + w] = z[x][:w]
    exp = ('ok', z, bytes(b))
    cls = 'FAIL'
    if kr == exp and cpu == kr:
        if md == kr:
            cls = 'agree'
        elif dr == 'st' and w == 32 and md[0] == 'ok' and md[1] == kr[1]:
            b7 = bytearray(kr[2])
            b7[off + 16:off + 32] = bytes(16)
            if md[2] == bytes(b7) and b7 != bytearray(kr[2]):
                cls = 'I-7'
    counts[cls] += 1
    print(f"{name:34} {hx:18} {cls}")
print(f"{counts['agree']} agree, {counts['I-7']} I-7 (the pre-fix model's ymm store: 16 bytes "
      f"then 16 zero bytes), {counts['FAIL']} FAIL, {len(cases)} not run")
sys.exit(1 if counts['FAIL'] or cases else 0)
