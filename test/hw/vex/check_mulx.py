"""Compare vex_gpr_hw's readback (this CPU) with Kraken's executed result for `mulx`
(EmitMulx.lean). Kraken's result must also equal the restated effect, computed here
independently: with w = 64 (name mulxq) or 32 (mulxd), x = rdx mod 2^w and y = src mod 2^w, lo
gets (x*y) mod 2^w and then hi gets (x*y) >> w (so hi wins when hi = lo), both zero-extended to
64 bits; every other register is unchanged. rsp is not compared.
Usage: check_mulx.py cases.tsv results.txt [--mutate]; with --mutate the expectation writes hi
before lo (lo wins when hi = lo) and exchanges the halves otherwise, a self-test that must fail on
every case whose two halves differ."""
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
    w = 64 if name.startswith('mulxq') else 32
    _, a, b_, c = name.split('-')[:4]
    hi, lo, src = int(a), int(b_), int(c)
    m = (1 << w) - 1
    v = (before[2] & m) * (before[src] & m)
    exp = list(before)
    if mutate:
        exp[hi] = v & m
        exp[lo] = v >> w
    else:
        exp[lo] = v & m
        exp[hi] = v >> w
    exp[4] = 0
    good = cpu == kr and kr == exp
    print(f"{name:24} {hx:12} {'agree' if good else 'DIFFER'}"
          + ('' if good else f"  cpu==kraken:{cpu == kr} kraken==restated:{kr == exp}"))
    ok += good
    bad += not good
print(f"{ok} agree, {bad} differ, {len(cases) - len(seen)} not run; CPU vs Kraken vs restated on "
      f"the 15 GPRs other than rsp")
