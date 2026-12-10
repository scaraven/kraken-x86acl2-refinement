# Independent computation of the btc [m], imm8 witness (SDM: CF := bit, bit := NOT bit, offset mod width)
mem = bytearray([0x34,0x12,0x00,0x00,0xEF,0xCD,0xAB,0x89,0xEF,0xCD,0xAB,0x89,0x67,0x45,0x23,0x01])
def btc(addr, nbytes, imm):
    off = addr - 0x600000
    x = int.from_bytes(mem[off:off+nbytes], 'little')
    bits = 8 * nbytes
    j = (imm & 0xFF) % bits   # imm8 byte, then mod operand width
    cf = (x >> j) & 1
    x ^= 1 << j
    mem[off:off+nbytes] = x.to_bytes(nbytes, 'little')
    print(f"addr {addr:#x} width {bits} bit {j} cf {cf} new {x:#0{2+2*nbytes}x}")
btc(0x600000, 2, 3)
btc(0x600004, 4, 33)
btc(0x600000 + 1*8, 8, 255)
print(mem.hex(' '))
