"""Compare mulx_mem_hw's readback (this CPU) with Kraken's executed result for `mulx hi, lo, [m]`
(EmitMulxM.lean). Kraken's result must also equal the restated effect, computed here
independently: with w = 64 (name mulxq) or 32 (mulxd), x = rdx mod 2^w and y = the w/8 data bytes
at offset 8 (little-endian), lo gets (x*y) mod 2^w and then hi gets (x*y) >> w (so hi wins when
hi = lo), both zero-extended to 64 bits; every other register is unchanged. rsp is not compared.
Usage: check_mulx_mem.py cases.tsv results.txt [--mutate]; with --mutate the expectation reads
the operand from offset 0 instead of 8, a self-test: it must fail on every case whose expectation
that changes (it does not when rdx = 0 mod 2^w, or when hi = lo and both high halves are equal);
the last line counts both."""
import sys

cases = {}
for l in open(sys.argv[1]):
    f = l.split()
    name, hx = f[:2]
    before = [int(x, 16) for x in f[2:18]]
    kr = [int(x, 16) for x in f[18:34]]
    data = bytes.fromhex(f[34])
    assert len(kr) == 16 and len(data) == 16, name
    cases[name] = (hx, before, kr, data)
mutate = '--mutate' in sys.argv
ok = bad = insensitive = 0
seen = set()
for l in open(sys.argv[2]):
    f = l.split()
    name = f[0]
    cpu = [int(x, 16) for x in f[1:17]]
    hx, before, kr, data = cases[name]
    seen.add(name)
    w = 64 if name.startswith('mulxq') else 32
    hi, lo = (int(x) for x in name.split('-')[1:3])
    m = (1 << w) - 1
    def expect(off):
        y = int.from_bytes(data[off:off + w // 8], 'little')
        v = (before[2] & m) * y
        e = list(before)
        e[lo] = v & m
        e[hi] = v >> w
        e[4] = 0
        return e
    exp = expect(0 if mutate else 8)
    if mutate and exp == expect(8):
        insensitive += 1
    good = cpu == kr and kr == exp
    print(f"{name:24} {hx:16} {'agree' if good else 'DIFFER'}"
          + ('' if good else f"  cpu==kraken:{cpu == kr} kraken==restated:{kr == exp}"))
    ok += good
    bad += not good
print(f"{ok} agree, {bad} differ, {len(cases) - len(seen)} not run; CPU vs Kraken vs restated on "
      f"the 15 GPRs other than rsp" + (f"; self-test: {insensitive} cases with an unchanged "
      f"expectation, {bad} of the other {len(seen) - insensitive} differ" if mutate else ""))
