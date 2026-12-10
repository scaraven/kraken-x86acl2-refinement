# Independent computation of the T4 pass-3 witness run (shld/shrd word [m], r16) from the SDM
# definitions: SHLD dest = high 16 bits of (dest:src) << n; SHRD dest = low 16 bits of
# (src:dest) >> n; count masked to 5 bits; result undefined if count > 16 for 16-bit operands.
def shld16(d, s, n):
    n &= 31; assert n <= 16
    return ((d << 16 | s) << n >> 16) & 0xFFFF
def shrd16(d, s, n):
    n &= 31; assert n <= 16
    return ((s << 16 | d) >> n) & 0xFFFF
mem = bytearray([0x34, 0x12, 0x78, 0x56, 0xBC, 0x9A, 0xF0, 0xDE])  # at 0x600000
r = dict(rcx=0xCCCCCCCCCCCCA021, rdx=0xDDDDDDDDDDDDBEEF, rbx=0xBBBBBBBBBBBBCAFE,
         rsi=0x600000, r8=1, r10=0xAAAAAAAAAAAA7777)
def rd(a): o = a - 0x600000; return mem[o] | mem[o+1] << 8
def wr(a, v): o = a - 0x600000; mem[o] = v & 0xFF; mem[o+1] = v >> 8
lo = lambda x: x & 0xFFFF
cl = r['rcx'] & 0xFF
print("start", mem.hex())
a = r['rsi']; wr(a, shld16(rd(a), lo(r['rcx']), 4)); print("after 0", mem.hex())
a = r['rsi'] + 2; wr(a, shld16(rd(a), lo(r['rdx']), cl)); print("after 1", mem.hex())
a = r['rsi'] + r['r8'] * 2 + 2; wr(a, shrd16(rd(a), lo(r['rbx']), cl)); print("after 2", mem.hex())
print("directive 3: shrd word [rsi+6], r10w, 20: masked count", 20 & 31, "> 16: word at 0x600006 undefined")
