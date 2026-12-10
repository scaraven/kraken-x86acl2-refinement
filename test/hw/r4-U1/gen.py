#!/usr/bin/env python3
"""Round 4 stage U1: raw-byte vectors (no Kraken) for MOVBE, ADCX, ADOX, (V)MOVMSKPS/PD.

gen.py N SEED MODEL_CASES RUNNER_INPUT
writes N cases per form, the same cases twice: one line per case for ModelRaw.lean, and the
runner.c input (V/G/M/C/E records). Code at 0x401000, a 64-byte random data block at 0x402000.
GPRs random (rsp never an operand); rflags random in CF PF AF ZF SF OF.
Memory operands: mod = 01, disp8, base from the registers that need no SIB/RIP form.
The (V)MOVMSK cases are two instructions: a (V)MOVDQU load of the XMM/YMM source from the data
block, then the mask instruction (register forms only; the memory form is #UD)."""
import random, sys

N, SEED = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(SEED)
DATA, CODE = 0x402000, 0x401000
BASES = [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15]
NOTSP = [i for i in range(16) if i != 4]


def rex(w, r, x, b, force=False):
    v = 0x40 | (w << 3) | ((r >> 3) << 2) | ((x >> 3) << 1) | (b >> 3)
    return [v] if (v != 0x40 or force) else []


def modrm(mod, reg, rm):
    return (mod << 6) | ((reg & 7) << 3) | (rm & 7)


def vex3(r, b, w, l, pp, mmmmm=1):
    return [0xC4, ((~r >> 3 & 1) << 7) | (1 << 6) | ((~b >> 3 & 1) << 5) | mmmmm,
            (w << 7) | (0xF << 3) | (l << 2) | pp]


def fresh():
    g = [rng.getrandbits(64) for _ in range(16)]
    g[4] = 0x7ffe00010000
    fl = 0x2 | sum(1 << b for b in (0, 2, 4, 6, 7, 11) if rng.getrandbits(1))
    return g, fl


def mem_operand(g, maxoff):
    b = rng.choice(BASES)
    boff = rng.randrange(0, 17)
    g[b] = DATA + boff
    d = rng.randrange(0, maxoff - boff + 1)
    return b, d


def movbe(dirn, width, regform=False):
    def f():
        g, fl = fresh()
        r = rng.choice(NOTSP)
        w = 1 if width == 64 else 0
        pre = [0x66] if width == 16 else []
        if regform:
            b = rng.choice(NOTSP)
            return pre + rex(w, r, 0, b) + [0x0F, 0x38, dirn, modrm(3, r, b)], g, fl, 1
        b, d = mem_operand(g, 64 - 8)
        return pre + rex(w, r, 0, b) + [0x0F, 0x38, dirn, modrm(1, r, b), d], g, fl, 1
    return f


def adx(pfx, width, memform):
    def f():
        g, fl = fresh()
        r = rng.choice(NOTSP)
        w = 1 if width == 64 else 0
        if memform:
            b, d = mem_operand(g, 64 - 8)
            return [pfx] + rex(w, r, 0, b) + [0x0F, 0x38, 0xF6, modrm(1, r, b), d], g, fl, 1
        b = rng.choice(NOTSP)
        return [pfx] + rex(w, r, 0, b) + [0x0F, 0x38, 0xF6, modrm(3, r, b)], g, fl, 1
    return f


def movmsk(pd):
    def f():
        g, fl = fresh()
        a = rng.randrange(16)
        b, d = mem_operand(g, 64 - 16)
        load = [0xF3] + rex(0, a, 0, b) + [0x0F, 0x6F, modrm(1, a, b), d]
        r = rng.choice(NOTSP)
        w = rng.getrandbits(1)
        op = ([0x66] if pd else []) + rex(w, r, 0, a) + [0x0F, 0x50, modrm(3, r, a)]
        return load + op, g, fl, 2
    return f


def vmovmsk(pd, l):
    def f():
        g, fl = fresh()
        a = rng.randrange(16)
        b, d = mem_operand(g, 64 - (32 if l else 16))
        load = vex3(a, b, 0, l, 2) + [0x6F, modrm(1, a, b), d]
        r = rng.choice(NOTSP)
        op = vex3(r, a, rng.getrandbits(1), l, 1 if pd else 0) + [0x50, modrm(3, r, a)]
        return load + op, g, fl, 2
    return f


FORMS = [(f"movbe-load{w}", movbe(0xF0, w)) for w in (16, 32, 64)]
FORMS += [(f"movbe-store{w}", movbe(0xF1, w)) for w in (16, 32, 64)]
FORMS += [(f"movbe-reg{w}", movbe(0xF0, w, True)) for w in (32, 64)]
FORMS += [(f"{n}{w}-{k}", adx(p, w, k == "m")) for n, p in (("adcx", 0x66), ("adox", 0xF3))
          for w in (32, 64) for k in ("r", "m")]
FORMS += [("movmskps", movmsk(False)), ("movmskpd", movmsk(True))]
FORMS += [(f"vmovmskp{s}-{8 << (l + 4)}", vmovmsk(s == "d", l)) for s in "sd" for l in (0, 1)]

with open(sys.argv[3], "w") as mc, open(sys.argv[4], "w") as ri:
    for name, f in FORMS:
        for i in range(N):
            code, g, fl, n = f()
            data = bytes(rng.getrandbits(8) for _ in range(64)).hex()
            cid = f"{name}/{i}"
            ch = bytes(code).hex()
            mc.write(" ".join([cid, str(n), ch] + [f"{x:x}" for x in g] +
                              [f"{fl:x}", f"{DATA:x}", data]) + "\n")
            ri.write(f"V {cid} {n}\nG " + " ".join(f"{x:x}" for x in g + [CODE, fl]) + "\n")
            ri.write(f"M {DATA:x} {data}\nC {CODE:x} {ch}\nE\n")
print(f"{len(FORMS)} forms x {N} cases", file=sys.stderr)
