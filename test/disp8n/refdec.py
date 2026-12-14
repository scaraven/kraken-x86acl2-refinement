"""An independent reference decoder for the memory forms the manual semantics intercepts, compared
with `decodeMemM` (KrakenRefinement/Manual/DecodeMem.lean) over random and mutated byte strings.

Written from the Intel SDM (Vol. 2A §2.1-2.2 legacy/REX, §3.1/2.3 VEX, §2.7 EVEX, §2.7.5 compressed
displacement, Tables 2-34/2-35 and the instruction pages' tuple types) and the intercepted set listed
in the DecodeMem module docstring, not from the Lean code. For every string it decides whether the
bytes are one of the intercepted forms and, if so, the operation, encoding family, vector length,
extended ModRM.reg, the REX-layout extension byte, ModRM, SIB, the offset of the displacement,
the immediate length, the V'vvvv register and, for EVEX, the disp8*N factor N (VL/8 for these Full
Mem / Full tuple-type forms without broadcast). The Lean side prints the same fields from
`decodeMemM`. Its N column is computed by DumpDec.lean as 4*KL from the decoded KL, not read from
`evexEA`, so it adds nothing beyond the KL comparison: the scale `evexEA` applies is checked by the
hardware vectors and the proofs, not here.

Usage (repo root):
  python3 -I test/disp8n/refdec.py WORKDIR [COUNT] [SEED]
Negative control: with REFDEC_REJECT_MOD1=1 the reference rejects EVEX ModRM.mod = 01, as the
decoder did before the disp8*N change, and must then disagree with `decodeMemM`.
Exits non-zero on any disagreement. Prints counts per class, including the EVEX mod = 01 cases."""
import os, random, subprocess, sys, collections

here = os.path.dirname(os.path.abspath(__file__))
repo = os.path.abspath(os.path.join(here, "..", ".."))
work = os.path.abspath(sys.argv[1])
count = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
os.makedirs(work, exist_ok=True)
rng = random.Random(seed)
reject_mod1 = os.environ.get("REFDEC_REJECT_MOD1") == "1"


def modrm_fields(m):
    return m >> 6, (m >> 3) & 7, m & 7


def disp_len(mod, rm, sib):
    """Displacement bytes for a 64-bit-address-size ModRM/SIB (SDM Table 2-2, 2-3)."""
    if mod == 1:
        return 1
    if mod == 2:
        return 4
    if rm == 5:
        return 4  # rip-relative
    if rm == 4 and (sib & 7) == 5:
        return 4  # no base
    return 0


def tail(bs, p):
    """ModRM at p, optional SIB; returns (modrm, sib, offset after them) or None."""
    if p >= len(bs):
        return None
    m = bs[p]
    mod, _, rm = modrm_fields(m)
    if mod == 3:
        return None
    if rm == 4:
        if p + 1 >= len(bs):
            return None
        return m, bs[p + 1], p + 2
    return m, 0, p + 1


def legacy(bs, p, np):
    if p >= len(bs):
        return None
    rex = 0
    if 0x40 <= bs[p] <= 0x47:  # REX with W = 0 directly before 0F
        rex = bs[p]
        p += 1
    if len(bs) < p + 3 or bs[p] != 0x0F:
        return None
    esc, opc = bs[p + 1], bs[p + 2]
    t = tail(bs, p + 3)
    if t is None:
        return None
    m, sib, M = t
    table = {(False, 0x38, 0x00): ("pshufb", 0), (False, 0x3A, 0x0F): ("palignr", 1),
             (False, 0x3A, 0x0E): ("pblendw", 1), (True, 0x38, 0xCB): ("sha256rnds2", 0),
             (True, 0x38, 0xCC): ("sha256msg1", 0), (True, 0x38, 0xCD): ("sha256msg2", 0)}
    if (np, esc, opc) not in table:
        return None
    op, imm = table[(np, esc, opc)]
    reg = (((rex >> 2) & 1) << 3) | ((m >> 3) & 7)
    return (op, "legacy", 4, reg, rex, m, sib, M, imm, 0, 0)


def vex(bs):
    if len(bs) < 2:
        return None
    if bs[0] == 0xC5:
        R, X, B = 1 - (bs[1] >> 7), 0, 0
        W, vvvv, L, pp = 0, (bs[1] >> 3) & 0xF, (bs[1] >> 2) & 1, bs[1] & 3
        p = 2
    else:
        if len(bs) < 3 or (bs[1] & 0x1F) != 1:  # map 0F only
            return None
        R, X, B = 1 - (bs[1] >> 7), 1 - ((bs[1] >> 6) & 1), 1 - ((bs[1] >> 5) & 1)
        W, vvvv, L, pp = bs[2] >> 7, (bs[2] >> 3) & 0xF, (bs[2] >> 2) & 1, bs[2] & 3
        p = 3
    if p >= len(bs):
        return None
    opc = bs[p]
    t = tail(bs, p + 1)
    if t is None or L != 0 or vvvv != 0xF:
        return None
    m, sib, M = t
    if (opc, pp) == (0x6E, 1):
        op = f"vmovToXmm{W}"
    elif (opc, pp) == (0x7E, 1):
        op = f"vmovFromXmm{W}"
    elif (opc, pp) == (0x7E, 2) and W == 0:
        op = "vmovToXmm1"
    elif (opc, pp) == (0xD6, 1) and W == 0:
        op = "vmovFromXmm1"
    else:
        return None
    rex = 0x40 | (R << 2) | (X << 1) | B
    return (op, "vex", 4, (R << 3) | ((m >> 3) & 7), rex, m, sib, M, 0, 0, 0)


def evex(bs):
    """62 P0 P1 P2 opcode ModRM [SIB] (SDM §2.7.1); P0 = R X B R' 0 0 m m, P1 = W vvvv 1 pp,
    P2 = z L'L b V' aaa."""
    if len(bs) < 6 or bs[0] != 0x62:
        return None
    P0, P1, P2, opc = bs[1], bs[2], bs[3], bs[4]
    if (bs[5] >> 6) == 3 or (reject_mod1 and (bs[5] >> 6) == 1):
        return None
    R, X, B, R2 = [1 - ((P0 >> k) & 1) for k in (7, 6, 5, 4)]
    mm = P0 & 3
    W, vv, pp = P1 >> 7, (P1 >> 3) & 0xF, P1 & 3
    z, LL, bb, V2, aaa = P2 >> 7, (P2 >> 5) & 3, (P2 >> 4) & 1, (P2 >> 3) & 1, P2 & 7
    common = (P0 >> 2) & 3 == 0 and (P1 >> 2) & 1 == 1 and z == 0 and bb == 0 and aaa == 0 \
        and LL != 3 and W == 0
    if not common:
        return None
    t = tail(bs, 5)
    if t is None:
        return None
    m, sib, M = t
    VL = 128 << LL
    KL = VL // 32
    N = VL // 8  # Full Mem (moves) and Full with b = 0 (vprord, vpsrld imm, vpternlogd)
    reg = (R2 << 4) | (R << 3) | ((m >> 3) & 7)
    rex = 0x40 | (R << 2) | (X << 1) | B
    vreg = ((1 - V2) << 4) | ((~vv) & 0xF)
    # moves: map 0F, vvvv = 1111b and V' = 1 (no second register)
    if mm == 1 and vv == 0xF and V2 == 1 and opc in (0x6F, 0x7F) and pp in (1, 2):
        name = {2: "vmovdqu32", 1: "vmovdqa32"}[pp] + ("1" if opc == 0x7F else "0")
        return (name, "evex", KL, reg, rex, m, sib, M, 0, 0, N)
    if pp != 1:
        return None
    if mm == 1 and opc == 0x72:
        if R != 0 or R2 != 0:  # the encoder's EVEX.R and R' = 0 only (DecodeMem docstring)
            return None
        sub = (m >> 3) & 7
        if sub == 0:
            return ("vprord", "evex", KL, reg, rex, m, sib, M, 1, vreg, N)
        if sub == 2:
            return ("vpsrld", "evex", KL, reg, rex, m, sib, M, 1, vreg, N)
        return None
    if mm == 3 and opc == 0x25:
        return ("vpternlogd", "evex", KL, reg, rex, m, sib, M, 1, vreg, N)
    return None


def ref(bs):
    if not bs:
        return None
    if bs[0] == 0x66:
        return legacy(bs, 1, False)
    if bs[0] in (0xC4, 0xC5):
        return vex(bs)
    if bs[0] == 0x62:
        return evex(bs)
    return legacy(bs, 0, True)


def rand_string():
    k = rng.random()
    if k < 0.70:  # EVEX, biased towards the intercepted forms
        P0 = rng.choice([rng.randrange(256), (rng.randrange(16) << 4) | rng.choice([1, 3]),
                         0xF1, 0xE1, 0x61, 0x71, 0xF3, 0x91])
        P1 = rng.choice([rng.randrange(256), 0x7E, 0x7D, 0x7C | rng.randrange(4),
                         (rng.randrange(16) << 3) | 4 | 1])
        P2 = rng.choice([rng.randrange(256), rng.choice([0x08, 0x28, 0x48, 0x68]),
                         rng.choice([0x00, 0x20, 0x40, 0x60]) | rng.choice([0, 8])])
        opc = rng.choice([0x6F, 0x7F, 0x72, 0x25, rng.randrange(256)])
        m = rng.choice([rng.randrange(256), (1 << 6) | rng.randrange(64), rng.randrange(64)])
        bs = [0x62, P0, P1, P2, opc, m] + [rng.randrange(256) for _ in range(rng.randrange(0, 7))]
    elif k < 0.85:  # VEX
        if rng.random() < 0.5:
            bs = [0xC5, rng.choice([rng.randrange(256), 0xF9, 0x79, 0xFA])]
        else:
            bs = [0xC4, rng.choice([rng.randrange(256), 0xE1, 0x61, 0x41]),
                  rng.choice([rng.randrange(256), 0x79, 0xF9, 0x7A])]
        bs += [rng.choice([0x6E, 0x7E, 0xD6, rng.randrange(256)])] + \
            [rng.randrange(256) for _ in range(rng.randrange(0, 7))]
    else:  # legacy
        bs = ([0x66] if rng.random() < 0.6 else []) + \
            ([0x40 | rng.randrange(8)] if rng.random() < 0.4 else []) + \
            [0x0F, rng.choice([0x38, 0x3A]), rng.choice([0x00, 0x0F, 0x0E, 0xCB, 0xCC, 0xCD,
                                                          rng.randrange(256)])] + \
            [rng.randrange(256) for _ in range(rng.randrange(0, 7))]
    if rng.random() < 0.05:  # mutate one byte
        i = rng.randrange(len(bs))
        bs[i] ^= 1 << rng.randrange(8)
    if rng.random() < 0.02:
        bs = [rng.randrange(256) for _ in range(rng.randrange(1, 12))]
    return bytes(bs)


strings = [rand_string() for _ in range(count)]
inp = os.path.join(work, "in.txt")
open(inp, "w").write("".join(s.hex() + "\n" for s in strings))
r = subprocess.run(["timeout", "1800", "lake", "env", "lean", "--run",
                    os.path.join(here, "DumpDec.lean")], cwd=repo, capture_output=True, text=True,
                   env=dict(os.environ, D8_IN=inp))
out = [l for l in r.stdout.splitlines() if "|" in l]
if r.returncode != 0 or len(out) != len(strings):
    sys.exit(f"DumpDec failed ({r.returncode}, {len(out)} lines):\n{r.stderr[-2000:]}")
bad = 0
cls = collections.Counter()
for s, l in zip(strings, out):
    h, rest = l.split("|", 1)
    assert h == s.hex()
    lean = None if rest == "none" else tuple(rest.split("|"))
    mine = ref(s)
    mine_s = None if mine is None else tuple(str(x) for x in mine)
    if lean != mine_s:
        bad += 1
        if bad <= 20:
            print("DIFFER", h, "lean", lean, "ref", mine_s)
        continue
    if mine is None:
        cls["none"] += 1
        continue
    op, enc, KL, _, _, m, sib, M, *_ = mine
    cls[enc] += 1
    if enc == "evex":
        mod, _, rm = modrm_fields(m)
        cls[f"evex mod={mod} VL={KL * 32}"] += 1
        if mod == 1 and M < len(s):
            d = s[M] - 256 if s[M] >= 128 else s[M]
            cls["evex mod=1 disp8 " + ("-128" if d == -128 else "127" if d == 127 else
                                         "neg" if d < 0 else "zero" if d == 0 else "pos")] += 1
print(f"strings: {len(strings)} seed {seed}; disagreements: {bad}")
for k in sorted(cls):
    print(f"  {k}: {cls[k]}")
sys.exit(1 if bad else 0)
