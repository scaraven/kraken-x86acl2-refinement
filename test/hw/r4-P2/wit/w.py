# Independent computation of the btc [m], r witness (SDM bit-string addressing: the offset register
# at the operand width, signed; word at A + floor(off / w) * (w / 8); bit off mod w; CF := bit,
# bit := NOT bit). Registers: rsi = 0x600004, rcx = 0x123456789abcffff (cx = -1),
# rdx = 0xdeadbeef00000021 (edx = 33), rbx = -52, r8 = 2.
mem = bytearray(range(0x00, 0x100, 0x11))
BASE = 0x600000
def sx(v, w):
    v &= (1 << w) - 1
    return v - (1 << w) if v >> (w - 1) else v
def btc(A, w, reg):
    off = sx(reg, w)
    n = w // 8
    word = A + (off // w) * n
    j = off % w
    o = word - BASE
    x = int.from_bytes(mem[o:o + n], 'little')
    cf = (x >> j) & 1
    x ^= 1 << j
    mem[o:o + n] = x.to_bytes(n, 'little')
    print(f"A {A:#x} width {w} offset {off} word {word:#x} bit {j} cf {cf} new {x:#0{2 + 2 * n}x}")
rsi, rcx, rdx, rbx, r8 = 0x600004, 0x123456789ABCFFFF, 0xDEADBEEF00000021, (-52) & (2**64 - 1), 2
btc(rsi, 16, rcx)
btc(rsi + 4, 32, rdx)
btc(rsi + r8 * 2, 64, rbx)
print(mem.hex(' '))
