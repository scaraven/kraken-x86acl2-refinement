"""Stage S1 scalar cases (cases.tsv) for RunCases.lean: tzcnt, lzcnt, popcnt, bsr at W16/W32/W64
with register and memory sources, and xchg at W8-W64 (register-register through 86/87 in both
operand orders and the accumulator form 90+r; and with a memory operand, not in the proved set).
Usage: python3 -I test/hw/s1/gen.py > test/hw/s1/cases.tsv"""
HEAP = 0x7ffe00001000
print("""# Stage S1 (doc/design/EXTEND-2.md "Stage S1 as landed"): the operations upstream Kraken added,
# scalar forms, encoded by Enc.enc. tzcnt/lzcnt (CF = source zero, ZF = result zero, PF AF SF OF
# undefined), popcnt (ZF = source zero, CF PF AF SF OF cleared), bsr (ZF = source zero, CF PF AF SF
# OF undefined; with a zero source Kraken and the model leave the destination unchanged), at 16, 32
# and 64 bits; sources 0, 1, the top bit, all ones, mixed values with set bits above the operand
# width, register and memory (heap via r12 with an index, and the stack); the destination
# prefilled with garbage (bsr with a zero source must keep it, including its upper half at 32
# bits). xchg: 8-bit with ah..bh, sil and REX registers; 16/32/64-bit through 87 /r in both
# orders (hint=swap), through 90+r (accumulator) and through 87 with hint=noacc; xchg %eax,%eax
# (87 c0, clears the upper half); xchg with memory (*_mem, not in the proved set).""")
ops = ["tzcnt", "lzcnt", "popcnt", "bsr"]
srcs = [("zero", 0), ("one", 1), ("top", None), ("ones", -1), ("mix", 0x0f0f00f0000a5a00),
        ("hi", 0x8000000000000000)]
widths = [("w", 16, "ax cx dx bx sp bp si di r8w r9w r10w r11w r12w r13w r14w r15w"),
          ("l", 32, "eax ecx edx ebx esp ebp esi edi r8d r9d r10d r11d r12d r13d r14d r15d"),
          ("q", 64, "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15")]
r64 = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
GARB = 0xdeadbeefcafef00d
pairs = [(9, 2), (1, 15), (3, 3)]   # (dst, src) encoding numbers; no rsp
flags = ["0000", "1111", "0101", "1010"]
n = 0
for op in ops:
    for sfx, w, names in widths:
        nm = names.split()
        for (sname, v) in srcs:
            if v is None:
                v = 1 << (w - 1)
            v &= (1 << 64) - 1
            for (d, s) in pairs:
                fl = flags[n % 4]
                n += 1
                regs = {r64[d]: GARB}
                regs[r64[s]] = v
                rs = ",".join(f"{k}=0x{val:x}" for k, val in regs.items())
                print(f"{op}{w}_{sname}_{d}_{s}\t{op} %{nm[s]}, %{nm[d]}\t{rs}\t{fl}")
        # memory sources: [r12 + rcx*2 + 4] and [rsp + 16], value written by the fifth column
        for (sname, v) in [("zero", 0), ("top", 1 << (w - 1)), ("mix", 0x0f0f00f0000a5a00)]:
            vb = v & ((1 << w) - 1)
            hexv = f"0x{vb:0{w // 4}x}"
            fl = flags[n % 4]
            n += 1
            print(f"{op}{w}_m_ix_{sname}\t{op} 4(%r12,%rcx,2), %{nm[9]}\tr12=0x{HEAP:x},rcx=0x10,"
                  f"r9=0x{GARB:x}\t{fl}\t0x{HEAP + 0x24:x}={hexv}")
            print(f"{op}{w}_m_sp_{sname}\t{op} 16(%rsp), %{nm[0]}\trax=0x{GARB:x}\t{fl}\t"
                  f"0x7ffecafee208={hexv}")
# xchg
w8 = [("al", "rax"), ("cl", "rcx"), ("ah", "rax"), ("bh", "rbx"), ("sil", "rsi"), ("r8b", "r8")]
vals = {"rax": 0x1111111111112211, "rcx": 0x3333333333334433, "rbx": 0x5555555555556655,
        "rsi": 0x7777777777778877, "r8": 0x9999999999990099, "r15": 0xbbbbbbbbbbbbccbb,
        "rdx": 0xddddddddddddeedd, "r9": 0x0123456789abcdef, "r10": 0xfedcba9876543210,
        "r11": 0x00000000ffffffff, "rbp": 0x8000000000000001, "rdi": 0x7fffffff80000000}
regs = ",".join(f"{k}=0x{v:x}" for k, v in vals.items())
for a, _ in w8:
    for b, _ in w8:
        if a == b:
            continue
        hi = a in ("ah", "bh") or b in ("ah", "bh")
        rex = a in ("sil", "r8b", "r15b") or b in ("sil", "r8b", "r15b")
        if hi and rex:
            continue
        print(f"xchg8_{a}_{b}\txchg %{a}, %{b}\t{regs}\t0000")
for sfx, w, names in widths:
    nm = names.split()
    for (a, b) in [(0, 1), (11, 0), (0, 0), (2, 3), (9, 10)]:
        if a == 4 or b == 4:
            continue
        base = f"xchg{w}_{a}_{b}"
        print(f"{base}\txchg %{nm[a]}, %{nm[b]}\t{regs}\t0000")
        print(f"{base}_swap\txchg %{nm[a]}, %{nm[b]}\t{regs}\t0000\thint=swap")
        print(f"{base}_noacc\txchg %{nm[a]}, %{nm[b]}\t{regs}\t0000\thint=noacc")
    print(f"xchg{w}_mem\txchg %{nm[9]}, 8(%r12)\t{regs},r12=0x{HEAP:x}\t0000")
print(f"xchg8_mem\txchg %cl, 8(%r12)\t{regs},r12=0x{HEAP:x}\t0000")
