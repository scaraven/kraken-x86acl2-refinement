#!/usr/bin/env python3
"""Writes cases.tsv: the round-4 stage P2 hardware cases for `btc [m], r` (`0F BB /r`, bit-string
addressing) at address size 64, widths 16, 32 and 64. The runner is stage T4's
`test/hw/t4/RunT4.lean` (RunCases.lean with `map=0xADDR+0xLEN` extra data regions).

Bit-string addressing: with the offset register's value `b` read at the operand width and
sign-extended, the CPU and Kraken access the operand-size word at `A + floor(b / w) * (w / 8)`
and complement bit `b mod w` of it; the model (issue I-110) accesses the one byte at
`A + floor(b / 8)` and complements bit `b mod 8` of it. These are the same bit, so wherever the
whole word is mapped the three sides should agree; where the word reaches into unmapped memory
but the byte does not, the CPU faults, Kraken fails and the model completes (I-110, MODEL WRONG).

Families (the case name's first field; `-in` marks a case where the whole word is mapped and
canonical, so Kraken has a step; `-probe` a case where some byte of the word is not):
  p2mr16 p2mr32 p2mr64   fixed offsets: 0, small, word boundaries, the extremes of the width
                         (2^(w-1) - 1, -2^(w-1)), large positive and negative; flags 0000/1111
  p2rnd16 p2rnd32 p2rnd64  pseudo-random offsets (seeded) over the whole width and over
                         +-2^20 bits, junk in the register bits above the width
  p2sh16 p2sh32 p2sh64   memory shapes: base + disp32, base + index*scale + disp8, rsp base,
                         r13/r12 bases (SIB/disp special cases), the offset register equal to
                         the base or the index register (the offset is then the address value)
  p2pg16 p2pg32 p2pg64   words straddling a 4 KiB page boundary with both pages mapped, the bit
                         in the low and in the high part of the word
  p2um16 p2um32 p2um64   words straddling into an unmapped page (probes): the bit in the mapped
                         part (I-110: CPU faults, Kraken fails, model completes) and in the
                         unmapped part (all three fault)
  p2wrap16..64           a canonical high-half base (toInt < 0) whose bit-string word lies in a
                         low mapped page (wrap modulo 2^64 of the address arithmetic)
  p2nc16 p2nc32 p2nc64   non-canonical bit-string words (probes; all three fault)
  p2edge16..64           (round 1) words ending on the last mapped byte before an unmapped page
                         or starting on the first mapped byte after one (`-in`)
  p2ncb32 p2ncb64        (round 1) a non-canonical base whose bit-string word is canonical and
                         mapped (`-in`; impossible at W16, see below)
"""
import random

HEAP = 0x7FFE00001000
HEAPLEN = 0x1000
RSP0 = 0x7FFECAFEE1F8
STACKLO = RSP0 - 0x800
STACKHI = RSP0 + 0x100
SFX = {16: "w", 32: "l", 64: "q"}
BYTES = {16: 2, 32: 4, 64: 8}
OFFREG = {16: "cx", 32: "ecx", 64: "rcx"}
CANON = 1 << 47
M64 = (1 << 64) - 1
rows = []


def add(name, text, regs, flags, maps=(), mem=None):
    r = ",".join(f"{k}=0x{x & M64:x}" for k, x in regs.items())
    ents = [f"0x{a:x}=0x{v & ((1 << (8 * n)) - 1):0{2 * n}x}" for a, v, n in (mem or [])]
    ents += [f"map=0x{a:x}+0x{n:x}" for a, n in maps]
    row = f"{name}\t{text}\t{r}\t{flags}"
    if ents:
        row += "\t" + ",".join(ents)
    rows.append(row)


def sx(v, w):
    v &= (1 << w) - 1
    return v - (1 << w) if v >> (w - 1) else v


def word_of(addr, b, w):
    """(word address, byte address) of bit offset b (already signed) from addr, modulo 2^64."""
    return (addr + (b // w) * BYTES[w]) & M64, (addr + (b // 8)) & M64


def builtin(a):
    return HEAP <= a < HEAP + HEAPLEN or STACKLO <= a < STACKHI


def maps_for(addr, b, w):
    """4 KiB pages holding every byte of the word (only canonical low-half addresses can be
    mapped); and whether the whole word is then mapped (the case is `-in`)."""
    wa, _ = word_of(addr, b, w)
    out, ok = [], True
    for k in range(BYTES[w]):
        a = (wa + k) & M64
        if builtin(a):
            continue
        if not (0x10000 <= a < CANON):
            ok = False
            continue
        pg = a & ~0xFFF
        if (pg, 0x1000) not in out:
            out.append((pg, 0x1000))
    return out, ok


def reg_value(b, w, junk):
    return (junk & ~((1 << w) - 1) & M64) | (b & ((1 << w) - 1))


def offset_case(fam, tag, w, base, b, flags, junk=0):
    maps, ok = maps_for(base, b, w)
    regs = {"rdi": base, "rcx": reg_value(b, w, junk)}
    add(f"{fam}{w}-{tag}-{flags}-{'in' if ok else 'probe'}", f"btc{SFX[w]} %{OFFREG[w]}, (%rdi)",
        regs, flags, maps)


rng = random.Random(4002)
for w in [16, 32, 64]:
    base = HEAP + 0x800
    top = (1 << (w - 1)) - 1
    fixed = [0, 1, 7, 8, w - 1, w, w + 1, 2 * w - 1, -1, -7, -8, -9, -w, -w - 1, 1000, -1000,
             top, -top - 1, top - 5, -top + 3]
    if w >= 32:
        fixed += [1 << 20, -(1 << 20), 8 * 0x12345, -8 * 0x12345 - 3]
    if w == 64:
        fixed += [1 << 34, -(1 << 34), 1 << 40, -(1 << 40), 8 * (CANON - base) - 1,
                  8 * (CANON - base), -8 * base, -8 * (base - 0x10000) - 1]
    for b in fixed:
        tag = f"o{'m' if b < 0 else ''}{abs(b):x}"
        for fl in ["0000", "1111"]:
            offset_case("p2mr", tag, w, base, b, fl,
                        junk=0xDEADBEEF_00000000 if w < 64 else 0)
    # pseudo-random offsets: over the whole width (mostly far away) and within +-2^20 bits
    for k in range(12):
        b = sx(rng.getrandbits(w), w)
        offset_case("p2rnd", f"full{k}", w, base, b, rng.choice(["0000", "1111", "1010", "0101"]),
                    junk=rng.getrandbits(64))
    for k in range(12):
        b = rng.randrange(-(1 << 20), 1 << 20) if w > 16 else sx(rng.getrandbits(16), 16)
        offset_case("p2rnd", f"near{k}", w, base, b, rng.choice(["0000", "1111", "1010", "0101"]),
                    junk=rng.getrandbits(64))

    # memory shapes
    n = BYTES[w]
    o = OFFREG[w]
    six = {16: "si", 32: "esi", 64: "rsi"}[w]
    sh = [
        ("disp32", f"btc{SFX[w]} %{six}, 0x700(%rdi)", {"rdi": HEAP + 0x10}, HEAP + 0x710),
        ("sib", f"btc{SFX[w]} %{six}, 3(%r12,%rbx,4)", {"r12": HEAP + 0x400, "rbx": 5},
         HEAP + 0x417),
        ("sib8", f"btc{SFX[w]} %{six}, -0x20(%rdi,%rbx,8)", {"rdi": HEAP + 0x600, "rbx": 7},
         HEAP + 0x618),
        ("rsp", f"btc{SFX[w]} %{six}, 0x10(%rsp)", {}, RSP0 + 0x10),
        ("r13", f"btc{SFX[w]} %{six}, (%r13)", {"r13": HEAP + 0x300}, HEAP + 0x300),
        ("r12", f"btc{SFX[w]} %{six}, (%r12)", {"r12": HEAP + 0x301}, HEAP + 0x301),
    ]
    for nm, text, regs, addr in sh:
        for b in [0, 5, w + 3, -3, 8 * 0x40 + 1, -8 * 0x40 - 1]:
            regs2 = dict(regs)
            regs2["rsi"] = b & M64
            maps, ok = maps_for(addr, b, w)
            add(f"p2sh{w}-{nm}-o{'m' if b < 0 else ''}{abs(b):x}-{'in' if ok else 'probe'}",
                text, regs2, "1111" if b & 1 else "0000", maps)
    # the offset register is the base register: the bit offset is the address itself (truncated
    # to w bits and sign-extended), so the word lies far away; map its page
    for addr in [HEAP + 0x100, HEAP + 0x7F3]:
        b = sx(addr, w)
        maps, ok = maps_for(addr, b, w)
        add(f"p2sh{w}-selfbase-{addr & 0xFFF:x}-{'in' if ok else 'probe'}",
            f"btc{SFX[w]} %{ {16: 'di', 32: 'edi', 64: 'rdi'}[w]}, (%rdi)", {"rdi": addr}, "0000",
            maps)
    # the offset register is the index register
    for ix in [5, -3, 0x41]:
        addr = (HEAP + 0x400 + 3 + 4 * ix) & M64
        maps, ok = maps_for(addr, ix, w)
        add(f"p2sh{w}-selfidx-{'m' if ix < 0 else ''}{abs(ix):x}-{'in' if ok else 'probe'}",
            f"btc{SFX[w]} %{ {16: 'bx', 32: 'ebx', 64: 'rbx'}[w]}, 3(%r12,%rbx,4)",
            {"r12": HEAP + 0x400, "rbx": ix & M64}, "1111", maps)

    # page crossing with both pages mapped: pages P and P+0x1000, the word at P+0x1000-n+k
    P = 0x5550000000
    for k in range(1, n):
        wa = P + 0x1000 - (n - k)
        for bitpos in sorted({0, 8 * (n - k) - 1, 8 * (n - k), w - 1}):
            # base A, offset b with floor(b / w) = 0 is impossible for an unaligned word unless
            # A = wa; use A = wa - (w / 8) * 3 and b = 3w + bitpos
            A = wa - 3 * n
            b = 3 * w + bitpos
            add(f"p2pg{w}-k{k}-bit{bitpos}-in", f"btc{SFX[w]} %{o}, (%rdi)",
                {"rdi": A, "rcx": b}, "1111" if bitpos & 1 else "0000",
                [(P, 0x1000), (P + 0x1000, 0x1000)])
    # straddling into an unmapped page: only P2 = 0x5560000000 is mapped
    P2 = 0x5560000000
    for k in range(1, n):
        wa = P2 + 0x1000 - (n - k)  # the last n-k bytes of the page, then k unmapped bytes
        for bitpos in sorted({0, 8 * (n - k) - 1, 8 * (n - k), w - 1}):
            where = "lo" if bitpos < 8 * (n - k) else "hi"
            add(f"p2um{w}-k{k}-bit{bitpos}{where}-probe", f"btc{SFX[w]} %{o}, (%rdi)",
                {"rdi": wa + 2 * n, "rcx": (-2 * w + bitpos) & M64}, "0000", [(P2, 0x1000)])
        # and below the start of a mapped page, with a negative offset
        P3 = 0x5570001000
        wa = P3 - k
        for bitpos in sorted({0, 8 * k - 1, 8 * k, w - 1}):
            where = "lo" if bitpos < 8 * k else "hi"
            add(f"p2um{w}-dn{k}-bit{bitpos}{where}-probe", f"btc{SFX[w]} %{o}, (%rdi)",
                {"rdi": wa + 5 * n, "rcx": (-5 * w + bitpos) & M64}, "1111", [(P3, 0x1000)])

    # a canonical high-half base whose bit-string word wraps to the low page 0x10000
    for (A, tgt) in [((-0x10) & M64, 0x10000), ((-0x1000) & M64, 0x10800)]:
        if w == 16:
            continue  # +-2^15 bits reach only +-4 KiB
        dist = tgt - (A - (1 << 64))
        if dist * 8 >= 1 << (w - 1):
            continue
        for bitpos in [0, w - 1]:
            b = dist * 8 + bitpos
            add(f"p2wrap{w}-{A & 0xFFFF:x}-bit{bitpos}-in", f"btc{SFX[w]} %{o}, (%rdi)",
                {"rdi": A, "rcx": b}, "0000", [(0x10000, 0x1000)])
    # non-canonical bit-string words
    if w == 64:
        for b in [8 * (CANON - HEAP), 1 << 62, -8 * (HEAP + 0x1000) - 64]:
            add(f"p2nc{w}-o{'m' if b < 0 else ''}{abs(b):x}-probe", f"btc{SFX[w]} %{o}, (%rdi)",
                {"rdi": HEAP, "rcx": b & M64}, "0000")
    else:
        # the base itself non-canonical, a small offset
        add(f"p2nc{w}-base-probe", f"btc{SFX[w]} %{o}, (%rdi)",
            {"rdi": 0x0000800000000010, "rcx": 3}, "0000")
        add(f"p2nc{w}-basehi-probe", f"btc{SFX[w]} %{o}, (%rdi)",
            {"rdi": 0xFFFF7FFFFFFFFFF0, "rcx": (-8) & M64}, "1111")

# Added in review round 1 (after the loop above, so the earlier rows keep their order).
# Words that end on the last mapped byte before an unmapped page (k = 0 of p2um) or start on the
# first mapped byte after one, at every width: Kraken has a step, and a CPU touching more than
# the operand word would fault here.
for w in [16, 32, 64]:
    n, o = BYTES[w], OFFREG[w]
    P2 = 0x5560000000
    wa = P2 + 0x1000 - n
    for bitpos in sorted({0, 8 * (n - 1), w - 1}):
        add(f"p2edge{w}-end-bit{bitpos}-in", f"btc{SFX[w]} %{o}, (%rdi)",
            {"rdi": wa + 2 * n, "rcx": (-2 * w + bitpos) & M64}, "0000", [(P2, 0x1000)])
    P3 = 0x5570001000
    for bitpos in sorted({0, 7, w - 1}):
        add(f"p2edge{w}-start-bit{bitpos}-in", f"btc{SFX[w]} %{o}, (%rdi)",
            {"rdi": P3 - 3 * n, "rcx": (3 * w + bitpos) & M64}, "1111", [(P3, 0x1000)])
# A non-canonical base whose bit-string word is canonical and mapped (Kraken and the model
# complete; the CPU checks only the final address). Not possible at W16: +-2^15 bits reach only
# +-4 KiB, and no page that close to the non-canonical range can be mapped. NCLO is mapped in
# the low half 0xC000000 bytes below 2^47 (within the +-2^31 bits of W32); at W64 also a word
# in HEAP, and one reached by wrapping from a high non-canonical base.
NCLO = 0x7FFFF4000000
for w in [32, 64]:
    o = OFFREG[w]
    cases = [("lo", 0x0000800000000010, NCLO + 0x100, [(NCLO, 0x1000)])]
    if w == 64:
        cases += [("loheap", 0x0000800000000010, HEAP + 0x100, []),
                  ("hiwrap", 0xFFFF7FFFFFFFFFF0, (1 << 64) + HEAP + 0x200, [])]
    for nm, A, tgt, mp in cases:
        for bitpos in [0, w - 1]:
            b = 8 * (tgt - A) + bitpos
            assert -(1 << (w - 1)) <= b < 1 << (w - 1)
            _, ok = maps_for(A, b, w) if not mp else (None, True)
            assert ok
            add(f"p2ncb{w}-{nm}-bit{bitpos}-in", f"btc{SFX[w]} %{o}, (%rdi)",
                {"rdi": A, "rcx": b & M64}, "1111" if bitpos else "0000", mp)

with open(__file__.rsplit("/", 1)[0] + "/cases.tsv", "w") as f:
    f.write("# Round 4 stage P2 hardware cases (generated by gen.py; see its docstring)\n")
    f.write("\n".join(rows) + "\n")
print(len(rows), "cases")
