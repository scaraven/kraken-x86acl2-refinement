"""Compare vex_gpr_hw's readback (this CPU) with Kraken's executed result for the BMI2 cases of
EmitBmi2.lean. Kraken's result must also equal the effect restated here independently: with
w = 64 (q) or 32 (d), x = src mod 2^w, the count = cnt (or the imm8 for rorx) mod w (masked to 5
or 6 bits); rorx rotates x right, shlx shifts left, shrx shifts right logically, sarx
arithmetically; the result (mod 2^w, zero-extended to 64 bits) goes to dst; every other register
is unchanged. rsp is not compared.
Usage: check_bmi2.py cases.tsv results.txt [--mutate]; --mutate takes the count unmasked
(modulo 256; a rotate by w or more then gives 0), a self-test that must fail on every case whose
count is at least w and whose effect that changes."""
import sys

cases = {}
for l in open(sys.argv[1]):
    f = l.split()
    name, hx = f[:2]
    before = [int(x, 16) for x in f[2:18]]
    kr = [int(x, 16) for x in f[18:34]]
    assert len(kr) == 16, name
    cases[name] = (hx, before, kr)
mutate = '--mutate' in sys.argv
ok = bad = 0
seen = set()
for l in open(sys.argv[2]):
    f = l.split()
    name = f[0]
    cpu = [int(x, 16) for x in f[1:17]]
    hx, before, kr = cases[name]
    seen.add(name)
    op, rest = name.split('-', 1)
    w = 64 if op.endswith('q') else 32
    op = op[:-1]
    a, b, c, imm = (int(x) for x in rest.split('-')[:4])
    m = (1 << w) - 1
    x = before[b] & m
    raw = imm if op == 'rorx' else before[c]
    k = (raw % 256) if mutate else (raw & (w - 1))
    if op == 'rorx':
        k2 = k % w if not mutate else k
        v = ((x >> k2) | (x << (w - k2))) & m if k2 < w else 0
    elif op == 'shlx':
        v = (x << k) & m
    elif op == 'shrx':
        v = x >> k
    else:
        sx = x - (1 << w) if x >> (w - 1) else x
        v = (sx >> k) & m
    exp = list(before)
    exp[a] = v
    exp[4] = 0
    good = cpu == kr and kr == exp
    print(f"{name:28} {hx:14} {'agree' if good else 'DIFFER'}"
          + ('' if good else f"  cpu==kraken:{cpu == kr} kraken==restated:{kr == exp}"))
    ok += good
    bad += not good
print(f"{ok} agree, {bad} differ, {len(cases) - len(seen)} not run; CPU vs Kraken vs restated on "
      f"the 15 GPRs other than rsp")
